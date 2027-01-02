import Tripod.Bounds

open scoped BigOperators

namespace Tripod

/-- Packing radix `R = 2^64` and half-radix `H = 2^63`. -/
def packRadix : ℕ := 2 ^ 64
def halfRadix : ℕ := 2 ^ 63
def Ncut : ℕ := 400

lemma packRadix_pos : 0 < packRadix := by decide
lemma one_lt_packRadix : 1 < packRadix := by decide
lemma halfRadix_pos : 0 < halfRadix := by decide
lemma packRadix_eq_two_mul_half : packRadix = 2 * halfRadix := by decide

/-- Zero-recursion power `powRadix k = packRadix ^ k` for `k ≤ 512`. -/
def powRadix (k : ℕ) : ℕ :=
  if k ≤ 256 then packRadix ^ k
  else packRadix ^ 256 * packRadix ^ (k - 256)

lemma powRadix_eq {k : ℕ} (hk : k ≤ 512) : powRadix k = packRadix ^ k := by
  unfold powRadix
  split_ifs with h
  · rfl
  · rw [← pow_add, show 256 + (k - 256) = k by omega]

/-- Truncate a packed natural number to its first `N` slots. -/
def truncPack (N x : ℕ) : ℕ := x % powRadix N

lemma truncPack_eq_pow {N : ℕ} (hN : N ≤ 512) (x : ℕ) : truncPack N x = x % packRadix ^ N := by
  unfold truncPack; rw [powRadix_eq hN]

/-- Extract the `k`-th base-`packRadix` slot of `x`. -/
def slot (x k : ℕ) : ℕ := (x / powRadix k) % packRadix

lemma slot_eq_pow (x : ℕ) {k : ℕ} (hk : k ≤ 512) : slot x k = (x / packRadix ^ k) % packRadix := by
  unfold slot; rw [powRadix_eq hk]

/-- `PackRep N f p m` means `coeff k f = slot p k - slot m k` for every `k < N`. -/
def PackRep (N : ℕ) (f : PS) (p m : ℕ) : Prop :=
  ∀ k < N, PowerSeries.coeff k f = (slot p k : ℤ) - (slot m k : ℤ)

/-- `BoundedPack N B x` means `x < R^N` and every slot `k < N` is `≤ B`. -/
def BoundedPack (N B x : ℕ) : Prop :=
  x < packRadix ^ N ∧ ∀ k < N, slot x k ≤ B

lemma boundedPack_mono {N B1 B2 x : ℕ} (hB : B1 ≤ B2) (hx : BoundedPack N B1 x) :
    BoundedPack N B2 x :=
  ⟨hx.1, fun k hk => le_trans (hx.2 k hk) hB⟩

lemma boundedPack_zero {N : ℕ} (hN : N ≤ 512) (B : ℕ) : BoundedPack N B 0 :=
  ⟨pow_pos packRadix_pos N, fun k hk => by rw [slot_eq_pow 0 (by omega)]; simp⟩

/-- Mask with value `c` in every slot `0 .. N - 1`. -/
def repeatMask (N c : ℕ) : ℕ := ((powRadix N - 1) / (packRadix - 1)) * c

lemma repeatMask_eq {N : ℕ} (hN : N ≤ 512) (c : ℕ) :
    repeatMask N c = ∑ k ∈ Finset.range N, c * packRadix ^ k := by
  unfold repeatMask
  rw [powRadix_eq hN]
  have hgeom : (packRadix - 1) * ∑ k ∈ Finset.range N, packRadix ^ k = packRadix ^ N - 1 := by
    clear hN
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ packRadix ^ n := Nat.one_le_pow n packRadix packRadix_pos
      have h2 : 1 ≤ packRadix := by decide
      have h3 : 1 ≤ packRadix ^ (n + 1) := Nat.one_le_pow (n + 1) packRadix packRadix_pos
      zify [h1, h2, h3]
      rw [pow_succ]
      ring
  have hdiv : (packRadix ^ N - 1) / (packRadix - 1) = ∑ k ∈ Finset.range N, packRadix ^ k := by
    rw [← hgeom, Nat.mul_div_cancel_left _ (by decide : 0 < packRadix - 1)]
  rw [hdiv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring

lemma eq_sum_slot {N x : ℕ} (hN : N ≤ 512) (hx : x < packRadix ^ N) :
    x = ∑ k ∈ Finset.range N, slot x k * packRadix ^ k := by
  have haux : ∀ M y, M ≤ 512 → y < packRadix ^ M →
      y = ∑ k ∈ Finset.range M, ((y / packRadix ^ k) % packRadix) * packRadix ^ k := by
    intro M
    induction M with
    | zero =>
      intro y _ hy
      simp only [pow_zero] at hy
      simp only [Finset.range_zero, Finset.sum_empty]
      omega
    | succ m ih =>
      intro y hm hy
      have hdiv_lt : y / packRadix < packRadix ^ m := by
        rw [pow_succ'] at hy; exact Nat.div_lt_of_lt_mul hy
      have hrec := ih (y / packRadix) (by omega) hdiv_lt
      rw [Finset.sum_range_succ']
      have hshift : ∑ k ∈ Finset.range m,
          (y / packRadix ^ (k + 1) % packRadix) * packRadix ^ (k + 1) =
          packRadix * ∑ k ∈ Finset.range m,
            ((y / packRadix) / packRadix ^ k % packRadix) * packRadix ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
      rw [hshift, ← hrec, pow_zero, Nat.div_one, mul_one, add_comm]
      exact (Nat.mod_add_div y packRadix).symm
  conv_lhs => rw [haux N x hN hx]
  apply Finset.sum_congr rfl; intro k hk
  rw [slot_eq_pow x (by simp only [Finset.mem_range] at hk; omega)]

lemma slot_sum_digits_pow {M : ℕ} (a : ℕ → ℕ) (ha : ∀ i < M, a i < packRadix) :
    ∀ k < M, ((∑ i ∈ Finset.range M, a i * packRadix ^ i) / packRadix ^ k) % packRadix = a k := by
  induction M generalizing a with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    have hR : 0 < packRadix := packRadix_pos
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range m, a (i + 1) * packRadix ^ (i + 1) =
        packRadix * ∑ i ∈ Finset.range m, a (i + 1) * packRadix ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; rw [pow_succ']; ring
    rw [hshift, pow_zero, mul_one, add_comm]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0 (by omega))]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (a 0 + packRadix * ∑ i ∈ Finset.range m, a (i + 1) * packRadix ^ i) / packRadix =
          ∑ i ∈ Finset.range m, a (i + 1) * packRadix ^ i := by
        rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt (ha 0 (by omega)), zero_add]
      rw [hdiv]
      exact ih (fun i => a (i + 1)) (fun i hi => ha (i + 1) (by omega)) k (by omega)

lemma slot_sum_digits {M : ℕ} (hM : M ≤ 512) (a : ℕ → ℕ) (ha : ∀ i < M, a i < packRadix) :
    ∀ k < M, slot (∑ i ∈ Finset.range M, a i * packRadix ^ i) k = a k := by
  intro k hk
  rw [slot_eq_pow _ (by omega)]
  exact slot_sum_digits_pow a ha k hk

lemma sum_digits_lt {M : ℕ} (a : ℕ → ℕ) (ha : ∀ i < M, a i < packRadix) :
    ∑ i ∈ Finset.range M, a i * packRadix ^ i < packRadix ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => ha i (by omega))
    have h2 : a m + 1 ≤ packRadix := ha m (by omega)
    have h3 : a m * packRadix ^ m + packRadix ^ m ≤ packRadix ^ m * packRadix := by
      have : a m * packRadix ^ m + packRadix ^ m = packRadix ^ m * (a m + 1) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ h2
    omega

lemma slot_truncPack {N x k : ℕ} (hN : N ≤ 512) (hk : k < N) :
    slot (truncPack N x) k = slot x k := by
  rw [slot_eq_pow _ (by omega), slot_eq_pow _ (by omega), truncPack_eq_pow hN]
  have hNsplit : N = k + 1 + (N - k - 1) := by omega
  have hpow : packRadix ^ N = packRadix ^ (k + 1) * packRadix ^ (N - k - 1) := by
    rw [← pow_add, ← hNsplit]
  have hRk : 0 < packRadix ^ k := pow_pos packRadix_pos k
  have hq : x = x % packRadix ^ N + packRadix ^ N * (x / packRadix ^ N) := (Nat.mod_add_div x _).symm
  have hmul : packRadix ^ N * (x / packRadix ^ N) =
      packRadix ^ k * (packRadix * (packRadix ^ (N - k - 1) * (x / packRadix ^ N))) := by
    rw [hpow, pow_succ]; ring
  have hdiv : x / packRadix ^ k =
      (x % packRadix ^ N) / packRadix ^ k +
        packRadix * (packRadix ^ (N - k - 1) * (x / packRadix ^ N)) := by
    conv_lhs => rw [hq, hmul]
    rw [Nat.add_mul_div_left _ _ hRk]
  rw [hdiv, Nat.add_mul_mod_self_left]

lemma truncPack_lt {N : ℕ} (hN : N ≤ 512) (x : ℕ) : truncPack N x < packRadix ^ N := by
  rw [truncPack_eq_pow hN]
  exact Nat.mod_lt x (pow_pos packRadix_pos N)

lemma slot_div_powRadix (x : ℕ) {s k : ℕ} (hs : s ≤ 512) (hsk : s + k ≤ 512) :
    slot (x / powRadix s) k = slot x (s + k) := by
  rw [slot_eq_pow _ (by omega), slot_eq_pow _ hsk, powRadix_eq hs,
    Nat.div_div_eq_div_mul, ← pow_add]

lemma slot_add_of_bounded {N Bx By x y : ℕ} (hN : N ≤ 512)
    (hx : BoundedPack N Bx x) (hy : BoundedPack N By y) (hB : Bx + By < packRadix) :
    ∀ k < N, slot (x + y) k = slot x k + slot y k := by
  intro k hk
  have hsum : x + y = ∑ i ∈ Finset.range N, (slot x i + slot y i) * packRadix ^ i := by
    conv_lhs => rw [eq_sum_slot hN hx.1, eq_sum_slot hN hy.1]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum]
  exact slot_sum_digits hN (fun i => slot x i + slot y i)
    (fun i hi => by have := hx.2 i hi; have := hy.2 i hi; omega) k hk

lemma boundedPack_add {N Bx By x y : ℕ} (hN : N ≤ 512)
    (hx : BoundedPack N Bx x) (hy : BoundedPack N By y) (hB : Bx + By < packRadix) :
    BoundedPack N (Bx + By) (x + y) := by
  have hsum : x + y = ∑ i ∈ Finset.range N, (slot x i + slot y i) * packRadix ^ i := by
    conv_lhs => rw [eq_sum_slot hN hx.1, eq_sum_slot hN hy.1]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hsum]
    exact sum_digits_lt (fun i => slot x i + slot y i)
      (fun i hi => by have := hx.2 i hi; have := hy.2 i hi; omega)
  · rw [slot_add_of_bounded hN hx hy hB k hk]
    exact Nat.add_le_add (hx.2 k hk) (hy.2 k hk)

lemma boundedPack_trunc_add {N Bx By x y : ℕ} (hN : N ≤ 512)
    (hx : BoundedPack N Bx x) (hy : BoundedPack N By y) (hB : Bx + By < packRadix) :
    BoundedPack N (Bx + By) (truncPack N (x + y)) := by
  refine ⟨truncPack_lt hN _, fun k hk => ?_⟩
  rw [slot_truncPack hN hk, slot_add_of_bounded hN hx hy hB k hk]
  exact Nat.add_le_add (hx.2 k hk) (hy.2 k hk)

lemma slot_mul_of_bounded {N Bx By x y : ℕ} (hN : N ≤ 512)
    (hx : BoundedPack N Bx x) (hy : BoundedPack N By y) (hB : N * Bx * By < packRadix) :
    ∀ k < N, slot (x * y) k = ∑ i ∈ Finset.range (k + 1), slot x i * slot y (k - i) := by
  let c : ℕ → ℕ := fun k =>
    ∑ i ∈ Finset.range N, if i ≤ k ∧ k - i < N then slot x i * slot y (k - i) else 0
  have hmul_eq : x * y = ∑ k ∈ Finset.range (2 * N), c k * packRadix ^ k := by
    conv_lhs => rw [eq_sum_slot hN hx.1, eq_sum_slot hN hy.1]
    rw [Finset.sum_mul]
    have hinner : ∀ i ∈ Finset.range N,
        slot x i * packRadix ^ i * (∑ j ∈ Finset.range N, slot y j * packRadix ^ j) =
          ∑ k ∈ Finset.range (2 * N),
            (if i ≤ k ∧ k - i < N then slot x i * slot y (k - i) else 0) * packRadix ^ k := by
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      rw [Finset.mul_sum]
      have hsplit : 2 * N = i + (N + (N - i)) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      have hz1 : ∑ k ∈ Finset.range i,
          (if i ≤ k ∧ k - i < N then slot x i * slot y (k - i) else 0) * packRadix ^ k = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hnot : ¬ (i ≤ k ∧ k - i < N) := by simp only [Finset.mem_range] at hk; omega
        simp [hnot]
      rw [hz1, zero_add, Finset.sum_range_add]
      have hz2 : ∑ t ∈ Finset.range (N - i),
          (if i ≤ i + (N + t) ∧ i + (N + t) - i < N then
            slot x i * slot y (i + (N + t) - i) else 0) * packRadix ^ (i + (N + t)) = 0 := by
        apply Finset.sum_eq_zero; intro t _; simp
      rw [hz2, add_zero]
      apply Finset.sum_congr rfl; intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have h1 : i ≤ i + j := by omega
      have h2 : i + j - i < N := by omega
      have hcond : i ≤ i + j ∧ i + j - i < N := ⟨h1, h2⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]; rw [Nat.add_sub_cancel_left, pow_add]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    dsimp only [c]; rw [Finset.sum_mul]
  have hc_lt : ∀ k < 2 * N, c k < packRadix := by
    intro k _
    have hle : c k ≤ ∑ _i ∈ Finset.range N, Bx * By := by
      apply Finset.sum_le_sum; intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      split_ifs with hcond
      · exact Nat.mul_le_mul (hx.2 i hiN) (hy.2 (k - i) hcond.2)
      · exact Nat.zero_le _
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have hmul_assoc : N * (Bx * By) = N * Bx * By := by ring
    omega
  intro k hk
  rw [slot_eq_pow _ (by omega), hmul_eq, slot_sum_digits_pow c hc_lt k (by omega)]
  dsimp only [c]
  have hsub : ∑ i ∈ Finset.range N, (if i ≤ k ∧ k - i < N then slot x i * slot y (k - i) else 0) =
      ∑ i ∈ Finset.range (k + 1), (if i ≤ k ∧ k - i < N then slot x i * slot y (k - i) else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    have hnot : ¬ (i ≤ k ∧ k - i < N) := by simp only [Finset.mem_range] at hi; omega
    simp [hnot]
  rw [hsub]
  apply Finset.sum_congr rfl; intro i hi
  have hcond : i ≤ k ∧ k - i < N := by simp only [Finset.mem_range] at hi; omega
  simp only [hcond.1, hcond.2, and_self, ↓reduceIte]

lemma boundedPack_trunc_mul {N Bx By x y : ℕ} (hN : N ≤ 512)
    (hx : BoundedPack N Bx x) (hy : BoundedPack N By y) (hB : N * Bx * By < packRadix) :
    BoundedPack N (N * Bx * By) (truncPack N (x * y)) := by
  refine ⟨truncPack_lt hN _, fun k hk => ?_⟩
  rw [slot_truncPack hN hk, slot_mul_of_bounded hN hx hy hB k hk]
  calc
    ∑ i ∈ Finset.range (k + 1), slot x i * slot y (k - i)
        ≤ ∑ _i ∈ Finset.range (k + 1), Bx * By := by
          apply Finset.sum_le_sum; intro i hi
          exact Nat.mul_le_mul (hx.2 i (by simp only [Finset.mem_range] at hi; omega))
            (hy.2 (k - i) (by omega))
    _ = (k + 1) * (Bx * By) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ N * (Bx * By) := Nat.mul_le_mul_right _ (by omega)
    _ = N * Bx * By := by ring

lemma slot_shift {N x s k : ℕ} (hN : N ≤ 512) (hs : s ≤ 512) (hk : k < N) :
    slot (truncPack N (x * powRadix s)) k = if s ≤ k then slot x (k - s) else 0 := by
  rw [slot_truncPack hN hk, slot_eq_pow _ (by omega), powRadix_eq hs]
  by_cases hsk : s ≤ k
  · simp only [hsk, ↓reduceIte]
    rw [slot_eq_pow _ (by omega)]
    have hpow : packRadix ^ k = packRadix ^ s * packRadix ^ (k - s) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (pow_pos packRadix_pos s)]
  · simp only [hsk, ↓reduceIte]
    have hpow : packRadix ^ s = packRadix ^ k * packRadix ^ (s - k) := by
      rw [← pow_add]; congr 1; omega
    have hsk1 : s - k = (s - k - 1) + 1 := by omega
    have hpow2 : packRadix ^ (s - k) = packRadix * packRadix ^ (s - k - 1) := by
      conv_lhs => rw [hsk1]; rw [pow_succ']
    have hmul : x * packRadix ^ s = (x * packRadix ^ (s - k)) * packRadix ^ k := by
      rw [hpow]; ring
    rw [hmul, Nat.mul_div_cancel _ (pow_pos packRadix_pos k), hpow2]
    have hfac : x * (packRadix * packRadix ^ (s - k - 1)) =
        packRadix * (x * packRadix ^ (s - k - 1)) := by ring
    rw [hfac, Nat.mul_mod_right]

lemma boundedPack_shift {N B x : ℕ} (hN : N ≤ 512) (hx : BoundedPack N B x) {s : ℕ} (hs : s ≤ 512) :
    BoundedPack N B (truncPack N (x * powRadix s)) := by
  refine ⟨truncPack_lt hN _, fun k hk => ?_⟩
  rw [slot_shift hN hs hk]
  split_ifs with h
  · exact hx.2 (k - s) (by omega)
  · exact Nat.zero_le _

/-- One-shot O(1) GMP check that `∀ k < N, slot m k ≤ slot p k` (when all slots `< halfRadix`). -/
def checkGeFast (N p m : ℕ) : Bool :=
  let mask := repeatMask N halfRadix
  ((p + mask - m) &&& mask) == mask

def checkLeFast (N B x : ℕ) : Bool :=
  checkGeFast N (repeatMask N B) x

/-- Soundness of the one-shot bitwise sentinel check! -/
theorem slot_le_of_checkGeFast {N p m : ℕ} (hN : N ≤ 512)
    (hp : BoundedPack N (halfRadix - 1) p) (hm : BoundedPack N (halfRadix - 1) m)
    (hcheck : checkGeFast N p m = true) :
    ∀ k < N, slot m k ≤ slot p k := by
  have hland : (p + repeatMask N halfRadix - m) &&& repeatMask N halfRadix =
      repeatMask N halfRadix := by
    unfold checkGeFast at hcheck
    exact of_decide_eq_true (by simpa [beq_iff_eq] using hcheck)
  let d : ℕ → ℕ := fun k => slot p k + halfRadix - slot m k
  have hd_lt : ∀ k < N, d k < packRadix := by
    intro k hk
    have hp1 := hp.2 k hk; have hm1 := hm.2 k hk
    dsimp only [d]; have := packRadix_eq_two_mul_half; have := halfRadix_pos; omega
  let D : ℕ := ∑ k ∈ Finset.range N, d k * packRadix ^ k
  have hD_add : D + m = p + repeatMask N halfRadix := by
    rw [eq_sum_slot hN hm.1, eq_sum_slot hN hp.1, repeatMask_eq hN halfRadix]
    dsimp only [D]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hm1 := hm.2 k hkN
    have hd_eq : d k + slot m k = slot p k + halfRadix := by dsimp only [d]; omega
    calc
      d k * packRadix ^ k + slot m k * packRadix ^ k = (d k + slot m k) * packRadix ^ k := by ring
      _ = (slot p k + halfRadix) * packRadix ^ k := by rw [hd_eq]
      _ = slot p k * packRadix ^ k + halfRadix * packRadix ^ k := by ring
  have hD_eq : p + repeatMask N halfRadix - m = D := by
    rw [← hD_add, Nat.add_sub_cancel]
  rw [hD_eq] at hland
  -- Helper: `x.testBit (64 * k + 63) = decide (halfRadix ≤ slot x k)` for `k < N`
  have htest : ∀ (x k : ℕ), k < N →
      x.testBit (64 * k + 63) = decide (halfRadix ≤ slot x k) := by
    intro x k hk
    rw [Nat.testBit_eq_decide_div_mod_eq, slot_eq_pow x (by omega)]
    have hpow : 2 ^ (64 * k + 63) = packRadix ^ k * halfRadix := by
      unfold packRadix halfRadix
      rw [← pow_mul, ← pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    set q := x / packRadix ^ k
    have hq_mod : (q / halfRadix) % 2 = ((q % packRadix) / halfRadix) % 2 := by
      have hdecomp : q = q % packRadix + packRadix * (q / packRadix) := (Nat.mod_add_div q packRadix).symm
      have hmul : packRadix * (q / packRadix) = halfRadix * (2 * (q / packRadix)) := by
        rw [packRadix_eq_two_mul_half]; ring
      conv_lhs => rw [hdecomp, hmul]
      rw [Nat.add_mul_div_left _ _ halfRadix_pos, Nat.add_mul_mod_self_left]
    rw [hq_mod]
    have hlt : q % packRadix < 2 * halfRadix := by
      rw [← packRadix_eq_two_mul_half]; exact Nat.mod_lt q packRadix_pos
    set r := q % packRadix / halfRadix with hr_def
    have hiff : r % 2 = 1 ↔ halfRadix ≤ q % packRadix := by
      have hdiv_le : r ≤ 1 := by
        have := Nat.div_lt_of_lt_mul (by omega : q % packRadix < halfRadix * 2)
        omega
      constructor
      · intro h1
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · rw [hr0] at h1; simp at h1
        · have hmul := (Nat.le_div_iff_mul_le halfRadix_pos).mp hrpos
          omega
      · intro hge
        have h1 : 1 ≤ r := (Nat.le_div_iff_mul_le halfRadix_pos).mpr (by omega)
        have hr1 : r = 1 := by omega
        rw [hr1]
    exact decide_eq_decide.mpr hiff
  intro k hk
  have hbit := congrArg (fun x => x.testBit (64 * k + 63)) hland
  rw [Nat.testBit_and, htest D k hk, htest (repeatMask N halfRadix) k hk] at hbit
  have hmask_slot : slot (repeatMask N halfRadix) k = halfRadix := by
    rw [repeatMask_eq hN halfRadix]
    exact slot_sum_digits hN (fun _ => halfRadix) (fun _ _ => by decide) k hk
  rw [hmask_slot] at hbit
  simp only [le_refl, decide_true, Bool.and_true, decide_eq_true_eq] at hbit
  have hD_slot : slot D k = d k := slot_sum_digits hN d hd_lt k hk
  rw [hD_slot] at hbit
  have hm1 := hm.2 k hk
  dsimp only [d] at hbit
  omega

lemma boundedPack_of_checkLeFast {N B x : ℕ} (hN : N ≤ 512) (hB : B ≤ halfRadix - 1)
    (hx : BoundedPack N (halfRadix - 1) x) (hcheck : checkLeFast N B x = true) :
    BoundedPack N B x := by
  have hmask : BoundedPack N (halfRadix - 1) (repeatMask N B) := by
    rw [repeatMask_eq hN B]
    refine ⟨sum_digits_lt (fun _ => B) (fun _ _ => by have := packRadix_eq_two_mul_half; have := halfRadix_pos; omega),
      fun k hk => ?_⟩
    rw [slot_sum_digits hN (fun _ => B) (fun _ _ => by have := packRadix_eq_two_mul_half; have := halfRadix_pos; omega) k hk]
    exact hB
  refine ⟨hx.1, fun k hk => ?_⟩
  have hle := slot_le_of_checkGeFast hN hmask hx hcheck k hk
  rw [repeatMask_eq hN B,
    slot_sum_digits hN (fun _ => B) (fun _ _ => by have := packRadix_eq_two_mul_half; have := halfRadix_pos; omega) k hk] at hle
  exact hle

lemma packRep_add {N Bf Bg pf mf pg mg : ℕ} {f g : PS} (hN : N ≤ 512)
    (hf : PackRep N f pf mf) (hg : PackRep N g pg mg)
    (hpf : BoundedPack N Bf pf) (hmf : BoundedPack N Bf mf)
    (hpg : BoundedPack N Bg pg) (hmg : BoundedPack N Bg mg)
    (hB : Bf + Bg < packRadix) :
    PackRep N (f + g) (truncPack N (pf + pg)) (truncPack N (mf + mg)) := by
  intro k hk
  rw [map_add, hf k hk, hg k hk, slot_truncPack hN hk, slot_truncPack hN hk,
    slot_add_of_bounded hN hpf hpg hB k hk, slot_add_of_bounded hN hmf hmg hB k hk]
  push_cast; ring

lemma packRep_sub {N Bf Bg pf mf pg mg : ℕ} {f g : PS} (hN : N ≤ 512)
    (hf : PackRep N f pf mf) (hg : PackRep N g pg mg)
    (hpf : BoundedPack N Bf pf) (hmf : BoundedPack N Bf mf)
    (hpg : BoundedPack N Bg pg) (hmg : BoundedPack N Bg mg)
    (hB : Bf + Bg < packRadix) :
    PackRep N (f - g) (truncPack N (pf + mg)) (truncPack N (mf + pg)) := by
  intro k hk
  rw [map_sub, hf k hk, hg k hk, slot_truncPack hN hk, slot_truncPack hN hk,
    slot_add_of_bounded hN hpf hmg hB k hk, slot_add_of_bounded hN hmf hpg hB k hk]
  push_cast; ring

lemma packRep_mul {N Bf Bg pf mf pg mg : ℕ} {f g : PS} (hN : N ≤ 512)
    (hf : PackRep N f pf mf) (hg : PackRep N g pg mg)
    (hpf : BoundedPack N Bf pf) (hmf : BoundedPack N Bf mf)
    (hpg : BoundedPack N Bg pg) (hmg : BoundedPack N Bg mg)
    (hB : 2 * (N * Bf * Bg) < packRadix) :
    PackRep N (f * g)
      (truncPack N (truncPack N (pf * pg) + truncPack N (mf * mg)))
      (truncPack N (truncPack N (pf * mg) + truncPack N (mf * pg))) := by
  have hB1 : N * Bf * Bg < packRadix := by omega
  have hpp := boundedPack_trunc_mul hN hpf hpg hB1
  have hmm := boundedPack_trunc_mul hN hmf hmg hB1
  have hpm := boundedPack_trunc_mul hN hpf hmg hB1
  have hmp := boundedPack_trunc_mul hN hmf hpg hB1
  intro k hk
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [slot_truncPack hN hk, slot_truncPack hN hk]
  rw [slot_add_of_bounded hN hpp hmm (by omega) k hk]
  rw [slot_add_of_bounded hN hpm hmp (by omega) k hk]
  rw [slot_truncPack hN hk, slot_truncPack hN hk, slot_truncPack hN hk, slot_truncPack hN hk]
  rw [slot_mul_of_bounded hN hpf hpg hB1 k hk, slot_mul_of_bounded hN hmf hmg hB1 k hk,
    slot_mul_of_bounded hN hpf hmg hB1 k hk, slot_mul_of_bounded hN hmf hpg hB1 k hk]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i f * PowerSeries.coeff (k - i) g =
        ((slot pf i * slot pg (k - i) : ℕ) : ℤ) + ((slot mf i * slot mg (k - i) : ℕ) : ℤ) -
        ((slot pf i * slot mg (k - i) : ℕ) : ℤ) - ((slot mf i * slot pg (k - i) : ℕ) : ℤ) := by
    intro i hi
    have hiN : i < N := by simp only [Finset.mem_range] at hi; omega
    rw [hf i hiN, hg (k - i) (by omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  push_cast; ring

lemma packRep_mul_pos {N Bf Bg pf mf pg : ℕ} {f g : PS} (hN : N ≤ 512)
    (hf : PackRep N f pf mf) (hg : PackRep N g pg 0)
    (hpf : BoundedPack N Bf pf) (hmf : BoundedPack N Bf mf)
    (hpg : BoundedPack N Bg pg)
    (hB : N * Bf * Bg < packRadix) :
    PackRep N (f * g) (truncPack N (pf * pg)) (truncPack N (mf * pg)) := by
  intro k hk
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [slot_truncPack hN hk, slot_truncPack hN hk,
    slot_mul_of_bounded hN hpf hpg hB k hk, slot_mul_of_bounded hN hmf hpg hB k hk]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i f * PowerSeries.coeff (k - i) g =
        ((slot pf i * slot pg (k - i) : ℕ) : ℤ) - ((slot mf i * slot pg (k - i) : ℕ) : ℤ) := by
    intro i hi
    have hiN : i < N := by simp only [Finset.mem_range] at hi; omega
    have h0 : slot 0 (k - i) = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
    rw [hf i hiN, hg (k - i) (by omega), h0]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  push_cast; rfl

lemma packRep_shift {N pf mf : ℕ} {f : PS} (hN : N ≤ 512) (hf : PackRep N f pf mf)
    {s : ℕ} (hs : s ≤ 512) :
    PackRep N (qX ^ s * f) (truncPack N (pf * powRadix s)) (truncPack N (mf * powRadix s)) := by
  intro k hk
  rw [slot_shift hN hs hk, slot_shift hN hs hk]
  by_cases hsk : s ≤ k
  · simp only [hsk, ↓reduceIte]
    have hkeq : k = (k - s) + s := by omega
    conv_lhs => rw [hkeq]
    rw [show qX ^ s = PowerSeries.X ^ s from rfl, PowerSeries.coeff_X_pow_mul]
    exact hf (k - s) (by omega)
  · simp only [hsk, ↓reduceIte, Nat.cast_zero, sub_self]
    exact coeff_X_pow_mul_zero f (by omega)

lemma packRep_of_eqMod {N pf mf : ℕ} {f g : PS} (hfg : EqMod (N - 1) f g)
    (hg : PackRep N g pf mf) : PackRep N f pf mf := by
  intro k hk
  rw [hfg k (by omega)]
  exact hg k hk

def packMonomial (N e : ℕ) : ℕ := if e < N then powRadix e else 0

lemma slot_packMonomial {N e k : ℕ} (hN : N ≤ 512) (hk : k < N) :
    slot (packMonomial N e) k = if k = e then 1 else 0 := by
  unfold packMonomial
  by_cases he : e < N
  · simp only [he, ↓reduceIte]
    have h1 : powRadix e = truncPack N (1 * powRadix e) := by
      rw [one_mul, truncPack_eq_pow hN, powRadix_eq (by omega)]
      exact (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_packRadix he)).symm
    rw [h1, slot_shift hN (by omega) hk]
    by_cases hke : k = e
    · subst hke; simp only [le_rfl, Nat.sub_self, ↓reduceIte]
      rw [slot_eq_pow 1 (by omega)]; simp [Nat.mod_eq_of_lt one_lt_packRadix]
    · by_cases hle : e ≤ k
      · simp only [hle, hke, ↓reduceIte]
        rw [slot_eq_pow 1 (by omega)]
        have hgt : 1 < packRadix ^ (k - e) := one_lt_pow₀ one_lt_packRadix (by omega)
        rw [Nat.div_eq_of_lt hgt]; simp
      · simp only [hle, hke, ↓reduceIte]
  · simp only [he, ↓reduceIte]
    have hne : k ≠ e := by omega
    simp only [hne, ↓reduceIte]; rw [slot_eq_pow 0 (by omega)]; simp

lemma boundedPack_monomial {N : ℕ} (hN : N ≤ 512) (e : ℕ) : BoundedPack N 1 (packMonomial N e) := by
  refine ⟨?_, fun k hk => by rw [slot_packMonomial hN hk]; split_ifs <;> omega⟩
  unfold packMonomial
  split_ifs with h
  · rw [powRadix_eq (by omega)]; exact Nat.pow_lt_pow_right one_lt_packRadix h
  · exact pow_pos packRadix_pos N

lemma packRep_monomial {N : ℕ} (hN : N ≤ 512) (e : ℕ) : PackRep N (qX ^ e) (packMonomial N e) 0 := by
  intro k hk
  have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
  rw [slot_packMonomial hN hk, h0, Nat.cast_zero, sub_zero]
  simp only [qX, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

/-- Chunked product builder for `D_inf` (8 chunks of 25 steps). -/
def packDChunk (N start : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | steps + 1, acc =>
    packDChunk N start steps (truncPack N (acc * (1 + powRadix (2 * (start + steps + 1)))))

lemma slot_mul_one_add_powRadix {N B x s : ℕ} (hN : N ≤ 512) (hs : s ≤ 512)
    (hx : BoundedPack N B x) (hB : 2 * B < packRadix) :
    (∀ k < N, slot (truncPack N (x * (1 + powRadix s))) k =
      slot x k + if s ≤ k then slot x (k - s) else 0) ∧
    BoundedPack N (2 * B) (truncPack N (x * (1 + powRadix s))) := by
  have htr : truncPack N (x * (1 + powRadix s)) =
      truncPack N (x + truncPack N (x * powRadix s)) := by
    rw [mul_add, mul_one, truncPack_eq_pow hN, truncPack_eq_pow hN, truncPack_eq_pow hN,
      ]; simp only [Nat.add_mod, Nat.mod_mod]
  have hsh := boundedPack_shift hN hx hs
  have hslot : ∀ k < N, slot (truncPack N (x * (1 + powRadix s))) k =
      slot x k + if s ≤ k then slot x (k - s) else 0 := by
    intro k hk
    rw [htr, slot_truncPack hN hk, slot_add_of_bounded hN hx hsh (by omega) k hk,
      slot_shift hN hs hk]
  refine ⟨hslot, truncPack_lt hN _, fun k hk => ?_⟩
  rw [hslot k hk]
  split_ifs with h
  · have := hx.2 k hk; have := hx.2 (k - s) (by omega); omega
  · have := hx.2 k hk; omega

lemma packRep_DChunk {N start steps : ℕ} (hN : N ≤ 512) (hsteps : 2 * (start + steps) ≤ 512) :
    ∀ (B acc : ℕ) (f : PS),
      BoundedPack N B acc → PackRep N f acc 0 → B * 2 ^ steps < halfRadix →
      PackRep N (f * ∏ j ∈ Finset.range steps, (1 + qX ^ (2 * (start + j + 1))))
        (packDChunk N start steps acc) 0 ∧
      BoundedPack N (B * 2 ^ steps) (packDChunk N start steps acc) := by
  induction steps with
  | zero =>
    intro B acc f hacc hf _
    simpa [packDChunk] using And.intro hf hacc
  | succ steps ih =>
    intro B acc f hacc hf hB
    have hs : 2 * (start + steps + 1) ≤ 512 := by omega
    have h2B : 2 * B < packRadix := by
      have hpow : 2 ≤ 2 ^ (steps + 1) := by
        rw [pow_succ]; have : 1 ≤ 2 ^ steps := Nat.one_le_pow _ _ (by omega); omega
      have hle : 2 * B ≤ B * 2 ^ (steps + 1) := by
        rw [mul_comm 2 B]; exact Nat.mul_le_mul_left B hpow
      have := packRadix_eq_two_mul_half; omega
    have ⟨hslot, hacc'⟩ := slot_mul_one_add_powRadix hN hs hacc h2B
    have hf' : PackRep N (f * (1 + qX ^ (2 * (start + steps + 1))))
        (truncPack N (acc * (1 + powRadix (2 * (start + steps + 1))))) 0 := by
      intro k hk
      have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
      rw [hslot k hk, h0, Nat.cast_zero, sub_zero, mul_add, mul_one, map_add, hf k hk, h0,
        Nat.cast_zero, sub_zero]
      push_cast; congr 1
      by_cases hsk : 2 * (start + steps + 1) ≤ k
      · simp only [hsk, ↓reduceIte]
        have hkeq : k = (k - 2 * (start + steps + 1)) + 2 * (start + steps + 1) := by omega
        rw [mul_comm f (qX ^ (2 * (start + steps + 1)))]
        conv_lhs => rw [hkeq]
        rw [show qX ^ (2 * (start + steps + 1)) = PowerSeries.X ^ (2 * (start + steps + 1)) from rfl,
          PowerSeries.coeff_X_pow_mul, hf (k - 2 * (start + steps + 1)) (by omega)]
        have h0' : slot 0 (k - 2 * (start + steps + 1)) = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [h0', Nat.cast_zero, sub_zero]
      · simp only [hsk, ↓reduceIte]
        exact coeff_mul_X_pow_zero f (by omega)
    have hB' : 2 * B * 2 ^ steps < halfRadix := by
      have : 2 * B * 2 ^ steps = B * 2 ^ (steps + 1) := by rw [pow_succ]; ring
      omega
    have ⟨hrep, hbd⟩ := ih (by omega) (2 * B) _ _ hacc' hf' hB'
    have hprod_eq : f * ∏ j ∈ Finset.range (steps + 1), (1 + qX ^ (2 * (start + j + 1))) =
        (f * (1 + qX ^ (2 * (start + steps + 1)))) *
          ∏ j ∈ Finset.range steps, (1 + qX ^ (2 * (start + j + 1))) := by
      rw [Finset.prod_range_succ]; ring
    have hB_eq : 2 * B * 2 ^ steps = B * 2 ^ (steps + 1) := by rw [pow_succ]; ring
    rw [hprod_eq, packDChunk]
    exact ⟨hrep, hB_eq ▸ hbd⟩

-- Exact kernel-verified hex witnesses for the 8 chunks of `D_inf`, `G_ser`, and `J_ser`.
def d25Val : ℕ := 0x36dea000000000000000000000000000383ed000000000000000000000000000399d10000000000000000000000000003af9a0000000000000000000000000003c5320000000000000000000000000003da910000000000000000000000000003efbc0000000000000000000000000004049d0000000000000000000000000004192c00000000000000000000000000042d6e0000000000000000000000000004414b000000000000000000000000000454bd000000000000000000000000000467c900000000000000000000000000047a5700000000000000000000000000048c6300000000000000000000000000049ded0000000000000000000000000004aee40000000000000000000000000004bf3f0000000000000000000000000004cf040000000000000000000000000004de1e0000000000000000000000000004ec860000000000000000000000000004fa43000000000000000000000000000507410000000000000000000000000005137a00000000000000000000000000051ef7000000000000000000000000000529a10000000000000000000000000005337700000000000000000000000000053c80000000000000000000000000000544ab00000000000000000000000000054bf300000000000000000000000000055262000000000000000000000000000557e800000000000000000000000000055c820000000000000000000000000005603b00000000000000000000000000056305000000000000000000000000000564dc000000000000000000000000000565cf000000000000000000000000000565cf000000000000000000000000000564dc000000000000000000000000000563050000000000000000000000000005603b00000000000000000000000000055c82000000000000000000000000000557e80000000000000000000000000005526200000000000000000000000000054bf3000000000000000000000000000544ab00000000000000000000000000053c8000000000000000000000000000053377000000000000000000000000000529a100000000000000000000000000051ef70000000000000000000000000005137a000000000000000000000000000507410000000000000000000000000004fa430000000000000000000000000004ec860000000000000000000000000004de1e0000000000000000000000000004cf040000000000000000000000000004bf3f0000000000000000000000000004aee400000000000000000000000000049ded00000000000000000000000000048c6300000000000000000000000000047a57000000000000000000000000000467c9000000000000000000000000000454bd0000000000000000000000000004414b00000000000000000000000000042d6e0000000000000000000000000004192c0000000000000000000000000004049d0000000000000000000000000003efbc0000000000000000000000000003da910000000000000000000000000003c5320000000000000000000000000003af9a000000000000000000000000000399d1000000000000000000000000000383ed00000000000000000000000000036dea000000000000000000000000000357cf000000000000000000000000000341af00000000000000000000000000032b89000000000000000000000000000315620000000000000000000000000002ff4e0000000000000000000000000002e94a0000000000000000000000000002d35a0000000000000000000000000002bd920000000000000000000000000002a7ef0000000000000000000000000002927400000000000000000000000000027d350000000000000000000000000002682a0000000000000000000000000002535b00000000000000000000000000023ed600000000000000000000000000022a98000000000000000000000000000216a3000000000000000000000000000203060000000000000000000000000001efbd0000000000000000000000000001dcc90000000000000000000000000001ca390000000000000000000000000001b8080000000000000000000000000001a634000000000000000000000000000194cd000000000000000000000000000183cc000000000000000000000000000173310000000000000000000000000001630800000000000000000000000000015349000000000000000000000000000143f500000000000000000000000000013516000000000000000000000000000126a5000000000000000000000000000118a100000000000000000000000000010b120000000000000000000000000000fdf20000000000000000000000000000f13e0000000000000000000000000000e4ff0000000000000000000000000000d92d0000000000000000000000000000cdc40000000000000000000000000000c2ce0000000000000000000000000000b8410000000000000000000000000000ae1b0000000000000000000000000000a46200000000000000000000000000009b0e0000000000000000000000000000921b0000000000000000000000000000899000000000000000000000000000008164000000000000000000000000000079940000000000000000000000000000722300000000000000000000000000006b0c0000000000000000000000000000644900000000000000000000000000005ddf000000000000000000000000000057c7000000000000000000000000000051fb00000000000000000000000000004c81000000000000000000000000000047510000000000000000000000000000426600000000000000000000000000003dc500000000000000000000000000003965000000000000000000000000000035430000000000000000000000000000316200000000000000000000000000002dbc00000000000000000000000000002a4c00000000000000000000000000002715000000000000000000000000000024120000000000000000000000000000213d00000000000000000000000000001e9b00000000000000000000000000001c25000000000000000000000000000019d7000000000000000000000000000017b4000000000000000000000000000015b7000000000000000000000000000013dc000000000000000000000000000012260000000000000000000000000000108f00000000000000000000000000000f1500000000000000000000000000000dba00000000000000000000000000000c7900000000000000000000000000000b5000000000000000000000000000000a40000000000000000000000000000009460000000000000000000000000000085f0000000000000000000000000000078d000000000000000000000000000006cd0000000000000000000000000000061b0000000000000000000000000000057b000000000000000000000000000004e900000000000000000000000000000463000000000000000000000000000003eb0000000000000000000000000000037e0000000000000000000000000000031a000000000000000000000000000002c10000000000000000000000000000027100000000000000000000000000000228000000000000000000000000000001e7000000000000000000000000000001ad000000000000000000000000000001780000000000000000000000000000014a00000000000000000000000000000121000000000000000000000000000000fb000000000000000000000000000000db000000000000000000000000000000be000000000000000000000000000000a40000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d50Val : ℕ := 0xe609ab40000000000000000000000000da71d9c0000000000000000000000000cf64aaf0000000000000000000000000c4dc3410000000000000000000000000bad2bf40000000000000000000000000b142ccc0000000000000000000000000a8271ba00000000000000000000000009f7a9a10000000000000000000000000973867200000000000000000000000008f5bda9000000000000000000000000087e0763000000000000000000000000080c1e82000000000000000000000000079fc1160000000000000000000000000738af8f00000000000000000000000006d6acce00000000000000000000000006797e970000000000000000000000000620ecd100000000000000000000000005ccc189000000000000000000000000057cc9700000000000000000000000000530d31300000000000000000000000004e8aeed00000000000000000000000004a42fdf00000000000000000000000004632a68000000000000000000000000042574c600000000000000000000000003eae75700000000000000000000000003b35bea000000000000000000000000037eadde000000000000000000000000034cba78000000000000000000000000031d604500000000000000000000000002f07f2d00000000000000000000000002c5f8d1000000000000000000000000029daff4000000000000000000000000027788870000000000000000000000000253680c000000000000000000000000023134fd0000000000000000000000000210d6de00000000000000000000000001f236a100000000000000000000000001d53e0800000000000000000000000001b9d7c7000000000000000000000000019fefd0000000000000000000000000018772d000000000000000000000000001704e47000000000000000000000000015a70d10000000000000000000000000145c9ac000000000000000000000000013248cd000000000000000000000000011fdf26000000000000000000000000010e7e3900000000000000000000000000fe182200000000000000000000000000ee9fe600000000000000000000000000e008fe00000000000000000000000000d2476a00000000000000000000000000c54fff00000000000000000000000000b917ef00000000000000000000000000ad94e600000000000000000000000000a2bd49000000000000000000000000009887cd000000000000000000000000008eeb930000000000000000000000000085e05d000000000000000000000000007d5e3500000000000000000000000000755d7c000000000000000000000000006dd7250000000000000000000000000066c46200000000000000000000000000601eab0000000000000000000000000059e0000000000000000000000000000054028d000000000000000000000000004e80bf0000000000000000000000000049557c00000000000000000000000000447bcc000000000000000000000000003feef1000000000000000000000000003baa950000000000000000000000000037aa7e0000000000000000000000000033eaa600000000000000000000000000306760000000000000000000000000002d1d19000000000000000000000000002a086400000000000000000000000000272628000000000000000000000000002473600000000000000000000000000021ed26000000000000000000000000001f90df000000000000000000000000001d5bfe000000000000000000000000001b4c0f00000000000000000000000000195ee5000000000000000000000000001792590000000000000000000000000015e45c0000000000000000000000000014531b0000000000000000000000000012dcc600000000000000000000000000117fa500000000000000000000000000103a30000000000000000000000000000f0ae6000000000000000000000000000df053000000000000000000000000000ce933000000000000000000000000000bf444000000000000000000000000000b104f000000000000000000000000000a3c49000000000000000000000000000977250000000000000000000000000008bfde0000000000000000000000000008159a000000000000000000000000000777790000000000000000000000000006e4a300000000000000000000000000065c640000000000000000000000000005de01000000000000000000000000000568c90000000000000000000000000004fc270000000000000000000000000004978300000000000000000000000000043a490000000000000000000000000003e3ff0000000000000000000000000003942900000000000000000000000000034a4c000000000000000000000000000306070000000000000000000000000002c6f200000000000000000000000000028ca8000000000000000000000000000256dc000000000000000000000000000225380000000000000000000000000001f76a0000000000000000000000000001cd330000000000000000000000000001a64d0000000000000000000000000001827500000000000000000000000000016179000000000000000000000000000143210000000000000000000000000001273500000000000000000000000000010d8d0000000000000000000000000000f5fd0000000000000000000000000000e0560000000000000000000000000000cc7a0000000000000000000000000000ba440000000000000000000000000000a98e00000000000000000000000000009a4200000000000000000000000000008c4100000000000000000000000000007f6d000000000000000000000000000073b4000000000000000000000000000068fd00000000000000000000000000005f310000000000000000000000000000564100000000000000000000000000004e1b000000000000000000000000000046aa00000000000000000000000000003fe4000000000000000000000000000039ba0000000000000000000000000000341b00000000000000000000000000002f0100000000000000000000000000002a5f000000000000000000000000000026270000000000000000000000000000225500000000000000000000000000001edf00000000000000000000000000001bba000000000000000000000000000018e300000000000000000000000000001651000000000000000000000000000013fd000000000000000000000000000011e40000000000000000000000000000100000000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d75Val : ℕ := 0x192ff9b000000000000000000000000017be5d4b0000000000000000000000001661035d0000000000000000000000001516dce800000000000000000000000013dee7e600000000000000000000000012b82f0b00000000000000000000000011a1ca09000000000000000000000000109adbb90000000000000000000000000fa291f10000000000000000000000000eb825ca0000000000000000000000000ddad9f10000000000000000000000000d09fa920000000000000000000000000c44dd960000000000000000000000000b8ae1240000000000000000000000000adb6b870000000000000000000000000a35eb7d0000000000000000000000000999d6d80000000000000000000000000906aa62000000000000000000000000087bea3d00000000000000000000000007f92091000000000000000000000000077ddd820000000000000000000000000709b796000000000000000000000000069c4a6d000000000000000000000000063536d200000000000000000000000005d4230a0000000000000000000000000578b9b80000000000000000000000000522a9ec00000000000000000000000004d1a770000000000000000000000000048569c7000000000000000000000000043dac3500000000000000000000000003fa2e1800000000000000000000000003bab1f8000000000000000000000000037efd8c0000000000000000000000000346da1c0000000000000000000000000312139500000000000000000000000002e0789e00000000000000000000000002b1daf500000000000000000000000002860e8e000000000000000000000000025ce9b4000000000000000000000000023645550000000000000000000000000211fc4100000000000000000000000001efeb4200000000000000000000000001cff16a00000000000000000000000001b1ef5e0000000000000000000000000195c76f000000000000000000000000017b5de50000000000000000000000000162985d000000000000000000000000014b5dd90000000000000000000000000135971200000000000000000000000001212dd8000000000000000000000000010e0d2800000000000000000000000000fc218000000000000000000000000000eb583e00000000000000000000000000db9fc400000000000000000000000000cce7ba00000000000000000000000000bf208300000000000000000000000000b23b5f00000000000000000000000000a62aa3000000000000000000000000009ae143000000000000000000000000009052e500000000000000000000000000867423000000000000000000000000007d3a1900000000000000000000000000749a75000000000000000000000000006c8bbd000000000000000000000000006504d9000000000000000000000000005dfd2f00000000000000000000000000576ce100000000000000000000000000514c5c000000000000000000000000004b947a00000000000000000000000000463eb2000000000000000000000000004144ba000000000000000000000000003ca0a200000000000000000000000000384d02000000000000000000000000003444a400000000000000000000000000308299000000000000000000000000002d026b0000000000000000000000000029bfcb0000000000000000000000000026b6a30000000000000000000000000023e34700000000000000000000000000214227000000000000000000000000001ecfe1000000000000000000000000001c8973000000000000000000000000001a6bec000000000000000000000000001874830000000000000000000000000016a0c00000000000000000000000000014ee3600000000000000000000000000135a9c0000000000000000000000000011e3ec0000000000000000000000000010882a000000000000000000000000000f4573000000000000000000000000000e1a21000000000000000000000000000d0495000000000000000000000000000c0341000000000000000000000000000b14d1000000000000000000000000000a37ef00000000000000000000000000096b550000000000000000000000000008adf10000000000000000000000000007feab00000000000000000000000000075c7a0000000000000000000000000006c67f00000000000000000000000000063bd60000000000000000000000000005bba8000000000000000000000000000545410000000000000000000000000004d7e9000000000000000000000000000472ef000000000000000000000000000415c30000000000000000000000000003bfd100000000000000000000000000037088000000000000000000000000000327770000000000000000000000000002e4240000000000000000000000000002a61a00000000000000000000000000026d0000000000000000000000000000023873000000000000000000000000000208150000000000000000000000000001db9f0000000000000000000000000001b2c100000000000000000000000000018d2f00000000000000000000000000016ab200000000000000000000000000014b0a00000000000000000000000000012df9000000000000000000000000000113530000000000000000000000000000fae70000000000000000000000000000e4810000000000000000000000000000d0010000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d100Val : ℕ := 0x1b107960000000000000000000000000197ab32200000000000000000000000017fbc68600000000000000000000000016927758000000000000000000000000153d994600000000000000000000000013fc0f9400000000000000000000000012ccccfe00000000000000000000000011aed1cf00000000000000000000000010a12baf0000000000000000000000000fa2f58f0000000000000000000000000eb355f30000000000000000000000000dd17ed30000000000000000000000000cfcad8e0000000000000000000000000c3429630000000000000000000000000b7743550000000000000000000000000ac556350000000000000000000000000a1dc53f000000000000000000000000097ffbff00000000000000000000000008eb6e73000000000000000000000000085f97b700000000000000000000000007dbfa0100000000000000000000000007601ecb00000000000000000000000006eb9590000000000000000000000000067df3df0000000000000000000000000616d57a00000000000000000000000005b5db3c000000000000000000000000055aab2e0000000000000000000000000504f0a600000000000000000000000004b45b4c00000000000000000000000004689f27000000000000000000000000042174cf00000000000000000000000003de9881000000000000000000000000039fca2b0000000000000000000000000364cdab000000000000000000000000032d69e700000000000000000000000002f968eb00000000000000000000000002c89823000000000000000000000000029ac783000000000000000000000000026fc9ad0000000000000000000000000247742100000000000000000000000002219e8100000000000000000000000001fe22b300000000000000000000000001dcdd1000000000000000000000000001bdabba00000000000000000000000001a06eb900000000000000000000000001850830000000000000000000000000016b5bc000000000000000000000000001534ea0000000000000000000000000013cc7d90000000000000000000000000127afab0000000000000000000000000113efad0000000000000000000000000101730900000000000000000000000000f025e500000000000000000000000000dff58b00000000000000000000000000d0d09a00000000000000000000000000c2a68100000000000000000000000000b567a700000000000000000000000000a90593000000000000000000000000009d727b0000000000000000000000000092a15e00000000000000000000000000888636000000000000000000000000007f158c0000000000000000000000000076448e000000000000000000000000006e094600000000000000000000000000665a2b000000000000000000000000005f2e4100000000000000000000000000587d4b00000000000000000000000000523f5f000000000000000000000000004c6d0d0000000000000000000000000046ff830000000000000000000000000041f035000000000000000000000000003d38fb0000000000000000000000000038d4350000000000000000000000000034bc7b0000000000000000000000000030ecb4000000000000000000000000002d6040000000000000000000000000002a12aa0000000000000000000000000026ffbd000000000000000000000000002423ad00000000000000000000000000217acd000000000000000000000000001f01a5000000000000000000000000001cb51b000000000000000000000000001a9228000000000000000000000000001895f30000000000000000000000000016bdf2000000000000000000000000001507a8000000000000000000000000001370c00000000000000000000000000011f727000000000000000000000000001098d5000000000000000000000000000f53df000000000000000000000000000e2695000000000000000000000000000d0f4f000000000000000000000000000c0c7a000000000000000000000000000b1cba000000000000000000000000000a3eb30000000000000000000000000009711b0000000000000000000000000008b2db000000000000000000000000000802d6000000000000000000000000000760010000000000000000000000000006c97900000000000000000000000000063e560000000000000000000000000005bdc0000000000000000000000000000547000000000000000000000000000004d95c00000000000000000000000000047422000000000000000000000000000416c00000000000000000000000000003c0a000000000000000000000000000037131000000000000000000000000000328000000000000000000000000000002e4920000000000000000000000000002a67200000000000000000000000000026d46000000000000000000000000000238aa000000000000000000000000000208400000000000000000000000000001dbc00000000000000000000000000001b2da00000000000000000000000000018d4200000000000000000000000000016ac000000000000000000000000000014b1400000000000000000000000000012e00000000000000000000000000000113580000000000000000000000000000faea0000000000000000000000000000e4830000000000000000000000000000d0020000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d125Val : ℕ := 0x1b4da12600000000000000000000000019b2b982000000000000000000000000182f13e600000000000000000000000016c16c3c00000000000000000000000015688eef0000000000000000000000001423587700000000000000000000000012f0b54100000000000000000000000011cf9fcb00000000000000000000000010bf204f0000000000000000000000000fbe4cb50000000000000000000000000ecc46e30000000000000000000000000de83c7d0000000000000000000000000d1166e00000000000000000000000000c4709a10000000000000000000000000b8872530000000000000000000000000ad4f8990000000000000000000000000a2bfcc9000000000000000000000000098ce7b600000000000000000000000008f72ada000000000000000000000000086a3f0800000000000000000000000007e5a4500000000000000000000000000768e23000000000000000000000000006f38658000000000000000000000000068524a6000000000000000000000000061d574d00000000000000000000000005bbbdc1000000000000000000000000055ffcb70000000000000000000000000509be4d00000000000000000000000004b8b113000000000000000000000000046c88070000000000000000000000000424facd00000000000000000000000003e1c4c900000000000000000000000003a2a51b00000000000000000000000003675ee3000000000000000000000000032fb86000000000000000000000000002fb7afe00000000000000000000000002ca7396000000000000000000000000029c719c000000000000000000000000027147360000000000000000000000000248c9730000000000000000000000000222cf9300000000000000000000000001ff331d00000000000000000000000001ddd01300000000000000000000000001be844d00000000000000000000000001a12f8a0000000000000000000000000185b3ab000000000000000000000000016bf4190000000000000000000000000153d5d3000000000000000000000000013d3fb0000000000000000000000000012819c600000000000000000000000001144d820000000000000000000000000101c5e800000000000000000000000000f06eff00000000000000000000000000e035f100000000000000000000000000d1094000000000000000000000000000c2d84500000000000000000000000000b5934f00000000000000000000000000a92bcf000000000000000000000000009d93eb0000000000000000000000000092be9000000000000000000000000000889fa8000000000000000000000000007f2bb0000000000000000000000000007657c9000000000000000000000000006e19f100000000000000000000000000666897000000000000000000000000005f3ab50000000000000000000000000058880500000000000000000000000000524898000000000000000000000000004c74f6000000000000000000000000004706470000000000000000000000000041f5fb000000000000000000000000003d3de50000000000000000000000000038d8600000000000000000000000000034c0020000000000000000000000000030efae000000000000000000000000002d62c0000000000000000000000000002a14c20000000000000000000000000027017c0000000000000000000000000024252000000000000000000000000000217c00000000000000000000000000001f02a2000000000000000000000000001cb5ea000000000000000000000000001a92d10000000000000000000000000018967c0000000000000000000000000016be6000000000000000000000000000150800000000000000000000000000001371060000000000000000000000000011f75e00000000000000000000000000109900000000000000000000000000000f5400000000000000000000000000000e26ae000000000000000000000000000d0f62000000000000000000000000000c0c88000000000000000000000000000b1cc4000000000000000000000000000a3eba000000000000000000000000000971200000000000000000000000000008b2de000000000000000000000000000802d8000000000000000000000000000760020000000000000000000000000006c97900000000000000000000000000063e560000000000000000000000000005bdc0000000000000000000000000000547000000000000000000000000000004d95c00000000000000000000000000047422000000000000000000000000000416c00000000000000000000000000003c0a000000000000000000000000000037131000000000000000000000000000328000000000000000000000000000002e4920000000000000000000000000002a67200000000000000000000000000026d46000000000000000000000000000238aa000000000000000000000000000208400000000000000000000000000001dbc00000000000000000000000000001b2da00000000000000000000000000018d4200000000000000000000000000016ac000000000000000000000000000014b1400000000000000000000000000012e00000000000000000000000000000113580000000000000000000000000000faea0000000000000000000000000000e4830000000000000000000000000000d0020000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d150Val : ℕ := 0x1b5383ab00000000000000000000000019b80b0b0000000000000000000000001833e18d00000000000000000000000016c5c203000000000000000000000000156c77cf0000000000000000000000001426de7500000000000000000000000012f3e18900000000000000000000000011d27abb00000000000000000000000010c1b1870000000000000000000000000fc09b2e0000000000000000000000000ece58f60000000000000000000000000dea17f00000000000000000000000000d1310f90000000000000000000000000c48872a0000000000000000000000000b89c7a50000000000000000000000000ad629ab0000000000000000000000000a2d0d33000000000000000000000000098ddab900000000000000000000000008f8036d000000000000000000000000086affd900000000000000000000000007e64fcb00000000000000000000000007697a8900000000000000000000000006f40d8b00000000000000000000000006859c7d000000000000000000000000061dc16800000000000000000000000005bc1b9600000000000000000000000005604f96000000000000000000000000050a076700000000000000000000000004b8f179000000000000000000000000046cc0ad00000000000000000000000004252c9100000000000000000000000003e1f07100000000000000000000000003a2cb5700000000000000000000000003678053000000000000000000000000032fd59200000000000000000000000002fb947000000000000000000000000002ca89ba000000000000000000000000029c84d7000000000000000000000000027157e10000000000000000000000000248d7df0000000000000000000000000222dc0700000000000000000000000001ff3dd700000000000000000000000001ddd94c00000000000000000000000001be8c3600000000000000000000000001a1364e0000000000000000000000000185b971000000000000000000000000016bf9030000000000000000000000000153d9fe000000000000000000000000013d433700000000000000000000000001281cc0000000000000000000000000011450020000000000000000000000000101c80000000000000000000000000000f070be00000000000000000000000000e0376400000000000000000000000000d10a7300000000000000000000000000c2d94200000000000000000000000000b5941e00000000000000000000000000a92c78000000000000000000000000009d94740000000000000000000000000092befe0000000000000000000000000088a000000000000000000000000000007f2bf600000000000000000000000000765800000000000000000000000000006e1a1c000000000000000000000000006668b8000000000000000000000000005f3ace00000000000000000000000000588818000000000000000000000000005248a6000000000000000000000000004c75000000000000000000000000000047064e0000000000000000000000000041f600000000000000000000000000003d3de80000000000000000000000000038d8620000000000000000000000000034c0030000000000000000000000000030efae000000000000000000000000002d62c0000000000000000000000000002a14c20000000000000000000000000027017c0000000000000000000000000024252000000000000000000000000000217c00000000000000000000000000001f02a2000000000000000000000000001cb5ea000000000000000000000000001a92d10000000000000000000000000018967c0000000000000000000000000016be6000000000000000000000000000150800000000000000000000000000001371060000000000000000000000000011f75e00000000000000000000000000109900000000000000000000000000000f5400000000000000000000000000000e26ae000000000000000000000000000d0f62000000000000000000000000000c0c88000000000000000000000000000b1cc4000000000000000000000000000a3eba000000000000000000000000000971200000000000000000000000000008b2de000000000000000000000000000802d8000000000000000000000000000760020000000000000000000000000006c97900000000000000000000000000063e560000000000000000000000000005bdc0000000000000000000000000000547000000000000000000000000000004d95c00000000000000000000000000047422000000000000000000000000000416c00000000000000000000000000003c0a000000000000000000000000000037131000000000000000000000000000328000000000000000000000000000002e4920000000000000000000000000002a67200000000000000000000000000026d46000000000000000000000000000238aa000000000000000000000000000208400000000000000000000000000001dbc00000000000000000000000000001b2da00000000000000000000000000018d4200000000000000000000000000016ac000000000000000000000000000014b1400000000000000000000000000012e00000000000000000000000000000113580000000000000000000000000000faea0000000000000000000000000000e4830000000000000000000000000000d0020000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d175Val : ℕ := 0x1b53e18000000000000000000000000019b85dea00000000000000000000000018342aa700000000000000000000000016c60269000000000000000000000000156cb0750000000000000000000000001427103900000000000000000000000012f40d3100000000000000000000000011d2a0f700000000000000000000000010c1d2f70000000000000000000000000fc0b8600000000000000000000000000ece72680000000000000000000000000dea2e140000000000000000000000000d1324340000000000000000000000000c4897d50000000000000000000000000b89d6110000000000000000000000000ad6361f0000000000000000000000000a2d17ed000000000000000000000000098de3f200000000000000000000000008f80b56000000000000000000000000086b069d00000000000000000000000007e6559100000000000000000000000007697f7300000000000000000000000006f411b60000000000000000000000000685a004000000000000000000000000061dc46200000000000000000000000005bc1e16000000000000000000000000056051ae000000000000000000000000050a092600000000000000000000000004b8f2ec000000000000000000000000046cc1e000000000000000000000000004252d8e00000000000000000000000003e1f14000000000000000000000000003a2cc00000000000000000000000000036780dc000000000000000000000000032fd60000000000000000000000000002fb94c800000000000000000000000002ca8a00000000000000000000000000029c850e0000000000000000000000000271580c0000000000000000000000000248d8000000000000000000000000000222dc2000000000000000000000000001ff3dea00000000000000000000000001ddd95a00000000000000000000000001be8c4000000000000000000000000001a136550000000000000000000000000185b976000000000000000000000000016bf9060000000000000000000000000153da00000000000000000000000000013d433800000000000000000000000001281cc0000000000000000000000000011450020000000000000000000000000101c80000000000000000000000000000f070be00000000000000000000000000e0376400000000000000000000000000d10a7300000000000000000000000000c2d94200000000000000000000000000b5941e00000000000000000000000000a92c78000000000000000000000000009d94740000000000000000000000000092befe0000000000000000000000000088a000000000000000000000000000007f2bf600000000000000000000000000765800000000000000000000000000006e1a1c000000000000000000000000006668b8000000000000000000000000005f3ace00000000000000000000000000588818000000000000000000000000005248a6000000000000000000000000004c75000000000000000000000000000047064e0000000000000000000000000041f600000000000000000000000000003d3de80000000000000000000000000038d8620000000000000000000000000034c0030000000000000000000000000030efae000000000000000000000000002d62c0000000000000000000000000002a14c20000000000000000000000000027017c0000000000000000000000000024252000000000000000000000000000217c00000000000000000000000000001f02a2000000000000000000000000001cb5ea000000000000000000000000001a92d10000000000000000000000000018967c0000000000000000000000000016be6000000000000000000000000000150800000000000000000000000000001371060000000000000000000000000011f75e00000000000000000000000000109900000000000000000000000000000f5400000000000000000000000000000e26ae000000000000000000000000000d0f62000000000000000000000000000c0c88000000000000000000000000000b1cc4000000000000000000000000000a3eba000000000000000000000000000971200000000000000000000000000008b2de000000000000000000000000000802d8000000000000000000000000000760020000000000000000000000000006c97900000000000000000000000000063e560000000000000000000000000005bdc0000000000000000000000000000547000000000000000000000000000004d95c00000000000000000000000000047422000000000000000000000000000416c00000000000000000000000000003c0a000000000000000000000000000037131000000000000000000000000000328000000000000000000000000000002e4920000000000000000000000000002a67200000000000000000000000000026d46000000000000000000000000000238aa000000000000000000000000000208400000000000000000000000000001dbc00000000000000000000000000001b2da00000000000000000000000000018d4200000000000000000000000000016ac000000000000000000000000000014b1400000000000000000000000000012e00000000000000000000000000000113580000000000000000000000000000faea0000000000000000000000000000e4830000000000000000000000000000d0020000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def d200Val : ℕ := 0x1b53e40000000000000000000000000019b8600200000000000000000000000018342c6600000000000000000000000016c603dc000000000000000000000000156cb1a80000000000000000000000001427113600000000000000000000000012f40e0000000000000000000000000011d2a1a000000000000000000000000010c1d3800000000000000000000000000fc0b8ce0000000000000000000000000ece72c00000000000000000000000000dea2e5a0000000000000000000000000d13246b0000000000000000000000000c4898000000000000000000000000000b89d6320000000000000000000000000ad636380000000000000000000000000a2d1800000000000000000000000000098de40000000000000000000000000008f80b60000000000000000000000000086b06a400000000000000000000000007e6559600000000000000000000000007697f7600000000000000000000000006f411b80000000000000000000000000685a005000000000000000000000000061dc46200000000000000000000000005bc1e16000000000000000000000000056051ae000000000000000000000000050a092600000000000000000000000004b8f2ec000000000000000000000000046cc1e000000000000000000000000004252d8e00000000000000000000000003e1f14000000000000000000000000003a2cc00000000000000000000000000036780dc000000000000000000000000032fd60000000000000000000000000002fb94c800000000000000000000000002ca8a00000000000000000000000000029c850e0000000000000000000000000271580c0000000000000000000000000248d8000000000000000000000000000222dc2000000000000000000000000001ff3dea00000000000000000000000001ddd95a00000000000000000000000001be8c4000000000000000000000000001a136550000000000000000000000000185b976000000000000000000000000016bf9060000000000000000000000000153da00000000000000000000000000013d433800000000000000000000000001281cc0000000000000000000000000011450020000000000000000000000000101c80000000000000000000000000000f070be00000000000000000000000000e0376400000000000000000000000000d10a7300000000000000000000000000c2d94200000000000000000000000000b5941e00000000000000000000000000a92c78000000000000000000000000009d94740000000000000000000000000092befe0000000000000000000000000088a000000000000000000000000000007f2bf600000000000000000000000000765800000000000000000000000000006e1a1c000000000000000000000000006668b8000000000000000000000000005f3ace00000000000000000000000000588818000000000000000000000000005248a6000000000000000000000000004c75000000000000000000000000000047064e0000000000000000000000000041f600000000000000000000000000003d3de80000000000000000000000000038d8620000000000000000000000000034c0030000000000000000000000000030efae000000000000000000000000002d62c0000000000000000000000000002a14c20000000000000000000000000027017c0000000000000000000000000024252000000000000000000000000000217c00000000000000000000000000001f02a2000000000000000000000000001cb5ea000000000000000000000000001a92d10000000000000000000000000018967c0000000000000000000000000016be6000000000000000000000000000150800000000000000000000000000001371060000000000000000000000000011f75e00000000000000000000000000109900000000000000000000000000000f5400000000000000000000000000000e26ae000000000000000000000000000d0f62000000000000000000000000000c0c88000000000000000000000000000b1cc4000000000000000000000000000a3eba000000000000000000000000000971200000000000000000000000000008b2de000000000000000000000000000802d8000000000000000000000000000760020000000000000000000000000006c97900000000000000000000000000063e560000000000000000000000000005bdc0000000000000000000000000000547000000000000000000000000000004d95c00000000000000000000000000047422000000000000000000000000000416c00000000000000000000000000003c0a000000000000000000000000000037131000000000000000000000000000328000000000000000000000000000002e4920000000000000000000000000002a67200000000000000000000000000026d46000000000000000000000000000238aa000000000000000000000000000208400000000000000000000000000001dbc00000000000000000000000000001b2da00000000000000000000000000018d4200000000000000000000000000016ac000000000000000000000000000014b1400000000000000000000000000012e00000000000000000000000000000113580000000000000000000000000000faea0000000000000000000000000000e4830000000000000000000000000000d0020000000000000000000000000000bd3e0000000000000000000000000000ac0e00000000000000000000000000009c5a00000000000000000000000000008e00000000000000000000000000000080e0000000000000000000000000000074e7000000000000000000000000000069fa00000000000000000000000000006000000000000000000000000000000056ea00000000000000000000000000004ea4000000000000000000000000000047180000000000000000000000000000403c00000000000000000000000000003a000000000000000000000000000000345200000000000000000000000000002f2c00000000000000000000000000002a80000000000000000000000000000026400000000000000000000000000000226800000000000000000000000000001eed00000000000000000000000000001bc4000000000000000000000000000018ea0000000000000000000000000000165600000000000000000000000000001400000000000000000000000000000011e60000000000000000000000000000100100000000000000000000000000000e4a00000000000000000000000000000cc000000000000000000000000000000b5e00000000000000000000000000000a1e0000000000000000000000000000090000000000000000000000000000000800000000000000000000000000000007180000000000000000000000000000064a00000000000000000000000000000592000000000000000000000000000004ec00000000000000000000000000000459000000000000000000000000000003d600000000000000000000000000000360000000000000000000000000000002f80000000000000000000000000000029c0000000000000000000000000000024900000000000000000000000000000200000000000000000000000000000001c000000000000000000000000000000186000000000000000000000000000001540000000000000000000000000000012800000000000000000000000000000100000000000000000000000000000000de000000000000000000000000000000c0000000000000000000000000000000a50000000000000000000000000000008e0000000000000000000000000000007a00000000000000000000000000000068000000000000000000000000000000590000000000000000000000000000004c00000000000000000000000000000040000000000000000000000000000000360000000000000000000000000000002e00000000000000000000000000000026000000000000000000000000000000200000000000000000000000000000001b00000000000000000000000000000016000000000000000000000000000000120000000000000000000000000000000f0000000000000000000000000000000c0000000000000000000000000000000a00000000000000000000000000000008000000000000000000000000000000060000000000000000000000000000000500000000000000000000000000000004000000000000000000000000000000030000000000000000000000000000000200000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
def gVal : ℕ := 0x64630cdc0000000061560c56000000005e5fe265000000005b7fea4e0000000058b582f000000000560011f100000000535effa90000000050d1b79f000000004e57abd2000000004bf0509200000000499b1d250000000047578ef8000000004525256500000000430362980000000040f1ce67000000003eeff277000000003cfd5afe000000003b199975000000003944410800000000377ce7140000000035c3260a00000000341699d8000000003276e05c0000000030e39c4d000000002f5c7198000000002de10602000000002c7103df000000002b0c16850000000029b1eb02000000002862329e00000000271c9f8f0000000025e0e59b0000000024aebc7c000000002385dcbc000000002266004200000000214ee4bd0000000020404896000000001f39eb59000000001e3b9039000000001d44faf0000000001c55f04c000000001b6e3895000000001a8d9c6d0000000019b3e57e0000000018e0e0a80000000018145b2100000000174e230f00000000168e098c0000000015d3e00900000000151f78b7000000001470a8a50000000013c74528000000001323242c0000000012841e6a0000000011ea0cb2000000001154c8700000000010c42db70000000010381894000000000fb065ac000000000f2cf414000000000eada2e2000000000e3251ad000000000dbae255000000000d4736b9000000000cd73118000000000c6ab5ea000000000c01a9a0000000000b9bf0f0000000000b3972b5000000000ada15a9000000000a7dc0cf000000000a245d370000000009cdd3b900000000097a0d75000000000928f5740000000008da768400000000088e7bbd000000000844f1f40000000007fdc5ce0000000007b8e41c0000000007763b62000000000735b9fc0000000006f74e4c0000000006bae86d0000000006807830000000000647ed7d00000000061139dd0000000005dc4e800000000005a91cb40000000005779740000000000547b0a20000000005195b6c0000000004ec8b920000000004c134c10000000004974aa900000000046ec2590000000004479094000000000421aa150000000003fd04eb0000000003d996d00000000003b7557600000000039637dc000000000376349e000000000357425500000000033958cc00000000031c6f740000000003007dbe0000000002e57c2f0000000002cb63000000000002b22a58000000000299cb700000000002823f3700000000026b7e7c000000000255832100000000024046ad00000000022bc292000000000217f14c000000000204ccf00000000001f24f860000000001e074090000000001cf35170000000001be8d460000000001ae780300000000019ef07200000000018ff194000000000181774d0000000001737d36000000000165feba000000000158f82a00000000014c657a00000000014042840000000001348bf60000000001293e1f00000000011e5539000000000113ce40000000000109a5dc0000000000ffd8a10000000000f663d40000000000ed446d0000000000e477480000000000dbf9f30000000000d3c9b10000000000cbe3a10000000000c445940000000000bced0a0000000000b5d7610000000000af02aa0000000000a86c9b0000000000a212d300000000009bf3900000000000960cbf0000000000905c3c00000000008ae06c00000000008597760000000000807f5c00000000007b96b3000000000076dbd20000000000724ce300000000006de8aa000000000069ad9a0000000000659a0d000000000061aceb00000000005de4cb00000000005a402d000000000056be140000000000535d3c0000000000501c4a00000000004cfa59000000000049f6480000000000470ed40000000000444335000000000041926900000000003efb4800000000003c7d2200000000003a1708000000000037c7ef0000000000358f400000000000336c1f0000000000315d9b00000000002f632c00000000002d7c0b00000000002ba761000000000029e4b2000000000028334f000000000026926e00000000002501a400000000002380580000000000220dcc000000000020a9a800000000001f535c00000000001e0a3b00000000001ccdfe00000000001b9e1f00000000001a7a05000000000019616d00000000001853df00000000001750d3000000000016580c00000000001569220000000000148393000000000013a72e000000000012d3960000000000120853000000000011453e00000000001089fe00000000000fd62800000000000f299d00000000000e840e00000000000de51600000000000d4c9c00000000000cba5600000000000c2def00000000000ba74d00000000000b263200000000000aaa4c00000000000a3385000000000009c1ab000000000009546d000000000008ebbf000000000008876d0000000000082730000000000007cb0400000000000772b50000000000071e05000000000006cced0000000000067f4200000000000634cd000000000005ed87000000000005a94c00000000000567e4000000000005294e000000000004ed6c000000000004b4070000000000047d2300000000000448a00000000000041650000000000003e637000000000003b8380000000000038c2a000000000003621000000000000339d10000000000031347000000000002ee78000000000002cb4c000000000002a99f00000000000289770000000000026ac30000000000024d5e0000000000023152000000000002168c000000000001fceb000000000001e47b000000000001cd29000000000001b6d9000000000001a1940000000000018d4900000000000179e2000000000001676500000000000155c500000000000144ea00000000000134dc000000000001259200000000000116f20000000000010908000000000000fbc8000000000000ef1b000000000000e310000000000000d798000000000000cca2000000000000c237000000000000b84e000000000000aed6000000000000a5d80000000000009d4c00000000000095200000000000008d5e00000000000086010000000000007ef8000000000000784b00000000000071f60000000000006be7000000000000662b00000000000060ba0000000000005b87000000000000569c00000000000051f10000000000004d7c0000000000004945000000000000454800000000000041770000000000003ddb0000000000003a730000000000003730000000000000341d00000000000031350000000000002e6c0000000000002bcd000000000000295400000000000026f600000000000024bc00000000000022a1000000000000209f0000000000001ebb0000000000001cf30000000000001b3e00000000000019a4000000000000182300000000000016b10000000000001558000000000000141200000000000012d900000000000011b600000000000010a40000000000000f9d0000000000000ea80000000000000dc20000000000000ce50000000000000c170000000000000b570000000000000a9e00000000000009f1000000000000095100000000000008b6000000000000082600000000000007a1000000000000071e00000000000006a8000000000000063900000000000005cd000000000000056a000000000000050e00000000000004b50000000000000463000000000000041800000000000003ce000000000000038a000000000000034c000000000000030f00000000000002d800000000000002a500000000000002730000000000000246000000000000021d00000000000001f400000000000001cf00000000000001ad000000000000018b000000000000016e00000000000001530000000000000138000000000000011f000000000000010a00000000000000f400000000000000e100000000000000d000000000000000bd00000000000000ae00000000000000a100000000000000920000000000000086000000000000007b00000000000000700000000000000066000000000000005e0000000000000055000000000000004d0000000000000047000000000000003f000000000000003a0000000000000035000000000000002f000000000000002b00000000000000270000000000000022000000000000001f000000000000001c0000000000000019000000000000001600000000000000150000000000000012000000000000000f000000000000000e000000000000000c000000000000000b000000000000000a000000000000000800000000000000070000000000000007000000000000000500000000000000050000000000000004000000000000000300000000000000030000000000000003000000000000000200000000000000010000000000000002000000000000000100000000000000010000000000000001
def jVal : ℕ := 0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001

def packPsiLoop (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => packPsiLoop N m + packMonomial N (m * (m + 1) / 2)

def packPsi : ℕ := packPsiLoop Ncut 28

def J_pred_fast (n : ℕ) : Bool :=
  if n % 2 = 0 then
    let t := n / 2
    (List.range 8).any (fun m => decide (4 * m ^ 2 + m ≤ t ∧ t ≤ 4 * m ^ 2 + 7 * m + 2))
  else
    let t := n / 2
    (List.range 8).any (fun m => decide (4 * m ^ 2 + 3 * m ≤ t ∧ t ≤ 4 * m ^ 2 + 5 * m))

def packJTree (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 1 ∧ J_pred_fast lo then packMonomial N lo else 0
  | fuel + 1, lo, len =>
    if len = 0 then 0
    else if len = 1 then (if J_pred_fast lo then packMonomial N lo else 0)
    else
      let half := len / 2
      packJTree N fuel lo half + packJTree N fuel (lo + half) (len - half)

def packSignedPair (N : ℕ) (e1 e2 : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | j + 1 =>
    let (p, m) := packSignedPair N e1 e2 j
    let term := packMonomial N (e1 j) + packMonomial N (e2 j)
    if (j + 1) % 2 = 0 then (p + term, m) else (p, m + term)

def packP : ℕ × ℕ :=
  packSignedPair Ncut (fun j => (j + 1) * (3 * (j + 1) - 1)) (fun j => (j + 1) * (3 * (j + 1) + 1)) 12
def packP4 : ℕ × ℕ :=
  packSignedPair Ncut (fun j => 2 * (j + 1) * (3 * (j + 1) - 1)) (fun j => 2 * (j + 1) * (3 * (j + 1) + 1)) 9
def packK : ℕ × ℕ :=
  packSignedPair Ncut (fun j => 2 * (j + 1) ^ 2 - (j + 1)) (fun j => 2 * (j + 1) ^ 2 + (j + 1)) 15

def packC1InnerLoop (N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | u + 1 =>
    let (p, m) := packC1InnerLoop N u
    let term := packMonomial N (u * (u + 1) / 2) + packMonomial N (u * (u + 1) / 2)
    if triSign (u : ℤ) = 1 then (p + term, m) else (p, m + term)

def packC1Inner (N j : ℕ) : ℕ × ℕ :=
  let (p, m) := packC1InnerLoop N j
  let term := packMonomial N (j * (j + 1) / 2)
  if triSign (j : ℤ) = 1 then (p + term, m) else (p, m + term)

def packC1Loop (N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | j + 1 =>
    let (p, m) := packC1Loop N j
    let (ip, im) := packC1Inner N j
    let sh := j * (j + 1)
    (p + truncPack N (ip * powRadix sh), m + truncPack N (im * powRadix sh))

def packC1 : ℕ × ℕ := packC1Loop Ncut 20

def packBPos : ℕ := truncPack Ncut (gVal * (1 + powRadix 4))
def packBNeg : ℕ := truncPack Ncut (truncPack Ncut (gVal * powRadix 2) + truncPack Ncut (gVal * powRadix 2))
def packJ2 : ℕ := truncPack Ncut (jVal * jVal)
def packBJPos : ℕ := truncPack Ncut (packBPos * packJ2)
def packBJNeg : ℕ := truncPack Ncut (packBNeg * packJ2)
def packP4SqPos : ℕ := truncPack Ncut (truncPack Ncut (packP4.1 * packP4.1) + truncPack Ncut (packP4.2 * packP4.2))
def packP4SqNeg : ℕ := truncPack Ncut (truncPack Ncut (packP4.1 * packP4.2) + truncPack Ncut (packP4.2 * packP4.1))
def packP4KPos : ℕ := truncPack Ncut (truncPack Ncut (packP4SqPos * packK.1) + truncPack Ncut (packP4SqNeg * packK.2))
def packP4KNeg : ℕ := truncPack Ncut (truncPack Ncut (packP4SqPos * packK.2) + truncPack Ncut (packP4SqNeg * packK.1))
def packPC1Pos : ℕ := truncPack Ncut (truncPack Ncut (packP.1 * packC1.1) + truncPack Ncut (packP.2 * packC1.2))
def packPC1Neg : ℕ := truncPack Ncut (truncPack Ncut (packP.1 * packC1.2) + truncPack Ncut (packP.2 * packC1.1))
def packH1Pos : ℕ := truncPack Ncut (truncPack Ncut (packBJPos + packP4KPos) + packPC1Neg)
def packH1Neg : ℕ := truncPack Ncut (truncPack Ncut (packBJNeg + packP4KNeg) + packPC1Pos)

def negMassSum (p m : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => negMassSum p m k + min 0 ((slot p (k + 1) : ℤ) - (slot m (k + 1) : ℤ))

-- Pure kernel `rfl` certificates!
lemma eq_d25 : packDChunk Ncut 0 25 1 = d25Val := rfl
lemma eq_d50 : packDChunk Ncut 25 25 d25Val = d50Val := rfl
lemma eq_d75 : packDChunk Ncut 50 25 d50Val = d75Val := rfl
lemma eq_d100 : packDChunk Ncut 75 25 d75Val = d100Val := rfl
lemma eq_d125 : packDChunk Ncut 100 25 d100Val = d125Val := rfl
lemma eq_d150 : packDChunk Ncut 125 25 d125Val = d150Val := rfl
lemma eq_d175 : packDChunk Ncut 150 25 d150Val = d175Val := rfl
lemma eq_d200 : packDChunk Ncut 175 25 d175Val = d200Val := rfl
lemma eq_g : truncPack Ncut (d200Val * packPsi) = gVal := rfl
lemma eq_j : packJTree Ncut 10 0 Ncut = jVal := rfl

lemma check_d25 : checkLeFast Ncut 500000000 d25Val = true := rfl
lemma check_d50 : checkLeFast Ncut 500000000 d50Val = true := rfl
lemma check_d75 : checkLeFast Ncut 500000000 d75Val = true := rfl
lemma check_d100 : checkLeFast Ncut 500000000 d100Val = true := rfl
lemma check_d125 : checkLeFast Ncut 500000000 d125Val = true := rfl
lemma check_d150 : checkLeFast Ncut 500000000 d150Val = true := rfl
lemma check_d175 : checkLeFast Ncut 500000000 d175Val = true := rfl
lemma check_d200 : checkLeFast Ncut 500000000 d200Val = true := rfl
lemma check_g : checkLeFast Ncut 20000000000 gVal = true := rfl
lemma check_j : checkLeFast Ncut 1 jVal = true := rfl
lemma check_h1 : checkGeFast Ncut packH1Pos packH1Neg = true := rfl
lemma check_b_mid : checkGeFast 46 (truncPack 46 (packBPos / powRadix 24)) (truncPack 46 (packBNeg / powRadix 24)) = true := rfl
lemma check_b0 : decide (slot packBNeg 0 ≤ slot packBPos 0) = true := rfl
lemma check_b_neg_mass : decide ((-8 : ℤ) ≤ negMassSum packBPos packBNeg 23) = true := rfl

/-- Step 1: `PackRep Ncut D_inf d200Val 0` and `BoundedPack Ncut 500000000 d200Val`. -/
lemma packRep_D : PackRep Ncut D_inf d200Val 0 ∧ BoundedPack Ncut 500000000 d200Val := by
  have hN : Ncut ≤ 512 := by decide
  have hB25 : 500000000 * 2 ^ 25 < halfRadix := by decide
  have hB500 : 500000000 ≤ halfRadix - 1 := by decide
  have h1_rep : PackRep Ncut (1 : PS) 1 0 := by
    have h := packRep_monomial hN 0
    simpa [packMonomial, Ncut, powRadix] using h
  have h1_bd : BoundedPack Ncut 500000000 1 := by
    have h := boundedPack_monomial hN 0
    have h1 : packMonomial Ncut 0 = 1 := by simp [packMonomial, Ncut, powRadix]
    rw [h1] at h
    exact boundedPack_mono (by omega) h
  have hstep : ∀ (start acc next : ℕ) (f : PS),
      2 * (start + 25) ≤ 512 →
      BoundedPack Ncut 500000000 acc →
      PackRep Ncut f acc 0 →
      packDChunk Ncut start 25 acc = next →
      checkLeFast Ncut 500000000 next = true →
      PackRep Ncut (f * ∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (start + j + 1)))) next 0 ∧
      BoundedPack Ncut 500000000 next := by
    intro start acc next f hs hacc hf heq hchk
    have ⟨hr, hb⟩ := packRep_DChunk hN hs 500000000 acc f hacc hf hB25
    rw [heq] at hr hb
    exact ⟨hr, boundedPack_of_checkLeFast hN hB500 (boundedPack_mono (by omega) hb) hchk⟩
  have ⟨r25, b25⟩ := hstep 0 1 d25Val 1 (by decide) h1_bd h1_rep eq_d25 check_d25
  have ⟨r50, b50⟩ := hstep 25 d25Val d50Val _ (by decide) b25 r25 eq_d50 check_d50
  have ⟨r75, b75⟩ := hstep 50 d50Val d75Val _ (by decide) b50 r50 eq_d75 check_d75
  have ⟨r100, b100⟩ := hstep 75 d75Val d100Val _ (by decide) b75 r75 eq_d100 check_d100
  have ⟨r125, b125⟩ := hstep 100 d100Val d125Val _ (by decide) b100 r100 eq_d125 check_d125
  have ⟨r150, b150⟩ := hstep 125 d125Val d150Val _ (by decide) b125 r125 eq_d150 check_d150
  have ⟨r175, b175⟩ := hstep 150 d150Val d175Val _ (by decide) b150 r150 eq_d175 check_d175
  have ⟨r200, b200⟩ := hstep 175 d175Val d200Val _ (by decide) b175 r175 eq_d200 check_d200
  have hmerge : ∀ a b,
      (∏ j ∈ Finset.range a, (1 + qX ^ (2 * (j + 1)))) *
      (∏ j ∈ Finset.range b, (1 + qX ^ (2 * (a + j + 1)))) =
      ∏ j ∈ Finset.range (a + b), (1 + qX ^ (2 * (j + 1))) := by
    intro a b
    rw [Finset.prod_range_add]
  have hprod200 :
      1 * (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (0 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (25 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (50 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (75 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (100 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (125 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (150 + j + 1)))) *
      (∏ j ∈ Finset.range 25, (1 + qX ^ (2 * (175 + j + 1)))) =
      qPoch (-(qX ^ 2)) 2 200 := by
    simp only [one_mul, zero_add]
    rw [hmerge 25 25, hmerge 50 25, hmerge 75 25, hmerge 100 25, hmerge 125 25,
      hmerge 150 25, hmerge 175 25]
    unfold qPoch
    apply Finset.prod_congr rfl; intro j _
    have : -(qX ^ 2) * qX ^ (2 * j) = -(qX ^ (2 * (j + 1))) := by
      rw [neg_mul, ← pow_add]; congr 2; ring
    rw [this, sub_neg_eq_add]
  rw [hprod200] at r200
  have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hn2 : PowerSeries.coeff 0 (-(qX ^ 2)) = 0 := by rw [map_neg, h2, neg_zero]
  have hmod1 := infProd_eqMod_prod_range (prodStable_qPoch hn2 (by omega : 1 ≤ 2))
    (N := 399) (M := 399) le_rfl
  have hmod2 : EqMod 399 (qPoch (-(qX ^ 2)) 2 399) (qPoch (-(qX ^ 2)) 2 200) := by
    apply prod_range_eqMod_of_ge (by omega)
    intro j hj _
    have hpow : -(qX ^ 2) * qX ^ (2 * j) = PowerSeries.C (-1 : ℤ) * qX ^ (2 * j + 2) := by
      simp only [map_neg, map_one, neg_mul, one_mul, ← pow_add]; congr 2; ring
    rw [hpow]
    exact eqMod_one_sub_X_pow_one (-1) (2 * j + 2) 399 (by omega)
  exact ⟨packRep_of_eqMod (eqMod_trans hmod1 hmod2) r200, b200⟩

/-- Step 2: `PackRep Ncut Psi packPsi 0` and `BoundedPack Ncut 28 packPsi`. -/
lemma packRep_Psi : PackRep Ncut Psi packPsi 0 ∧ BoundedPack Ncut 28 packPsi := by
  have hN : Ncut ≤ 512 := by decide
  have hloop : ∀ m ≤ 28,
      PackRep Ncut (∑ k ∈ Finset.range m, qX ^ (k * (k + 1) / 2)) (packPsiLoop Ncut m) 0 ∧
      BoundedPack Ncut m (packPsiLoop Ncut m) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun k hk => by simp only [Finset.sum_range_zero, map_zero, packPsiLoop]; rw [slot_eq_pow 0 (by omega)]; simp,
        boundedPack_zero hN 0⟩
    | succ m ih =>
      intro hm
      have ⟨hr, hb⟩ := ih (by omega)
      have hm_rep := packRep_monomial hN (m * (m + 1) / 2)
      have hm_bd := boundedPack_monomial hN (m * (m + 1) / 2)
      have hsum_bd := boundedPack_add hN hb hm_bd (by have := packRadix_pos; unfold packRadix; omega)
      have hsum_rep : PackRep Ncut
          ((∑ k ∈ Finset.range m, qX ^ (k * (k + 1) / 2)) + qX ^ (m * (m + 1) / 2))
          (packPsiLoop Ncut m + packMonomial Ncut (m * (m + 1) / 2)) 0 := by
        intro k hk
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [map_add, hr k hk, hm_rep k hk,
          slot_add_of_bounded hN hb hm_bd (by unfold packRadix; omega) k hk, h0]
        push_cast; ring
      rw [← Finset.sum_range_succ] at hsum_rep
      exact ⟨hsum_rep, hsum_bd⟩
  have ⟨hr, hb⟩ := hloop 28 le_rfl
  have hmod : EqMod (Ncut - 1) Psi (∑ k ∈ Finset.range 28, qX ^ (k * (k + 1) / 2)) := by
    intro d hd
    unfold Psi infSum
    rw [PowerSeries.coeff_mk, map_sum]
    by_cases h28 : 28 ≤ d + 1
    · symm
      apply Finset.sum_subset (Finset.range_mono h28)
      intro k _ hnot
      have hge : 28 ≤ k := by simp only [Finset.mem_range] at hnot; omega
      have hgt : d < k * (k + 1) / 2 := by
        have : 28 * 29 ≤ k * (k + 1) := Nat.mul_le_mul hge (by omega)
        unfold Ncut at hd; omega
      simp [qX, PowerSeries.coeff_X_pow, show d ≠ k * (k + 1) / 2 by omega]
    · apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ 28))
      intro k _ hnot
      have hge : d + 1 ≤ k := by simp only [Finset.mem_range] at hnot; omega
      have hgt : d < k * (k + 1) / 2 := by
        have : 2 * k ≤ k * (k + 1) := by nlinarith
        omega
      simp [qX, PowerSeries.coeff_X_pow, show d ≠ k * (k + 1) / 2 by omega]
  exact ⟨packRep_of_eqMod hmod hr, hb⟩

/-- Step 3: `PackRep Ncut G_ser gVal 0` and `BoundedPack Ncut 20000000000 gVal`. -/
lemma packRep_G : PackRep Ncut G_ser gVal 0 ∧ BoundedPack Ncut 20000000000 gVal := by
  have hN : Ncut ≤ 512 := by decide
  have ⟨hDr, hDb⟩ := packRep_D
  have ⟨hPr, hPb⟩ := packRep_Psi
  have hB : Ncut * 500000000 * 28 < packRadix := by decide
  have hGr := packRep_mul_pos hN hDr hPr hDb (boundedPack_zero hN _) hPb hB
  have hGb_raw := boundedPack_trunc_mul hN hDb hPb hB
  rw [eq_g] at hGr hGb_raw
  have hGb := boundedPack_of_checkLeFast hN (by decide)
    (boundedPack_mono (by decide) hGb_raw) check_g
  exact ⟨hGr, hGb⟩

/-- Step 4: `PackRep Ncut b_ser packBPos packBNeg` and `BoundedPack Ncut 40000000000`. -/
lemma packRep_b :
    PackRep Ncut b_ser packBPos packBNeg ∧
    BoundedPack Ncut 40000000000 packBPos ∧
    BoundedPack Ncut 40000000000 packBNeg := by
  have hN : Ncut ≤ 512 := by decide
  have ⟨hGr, hGb⟩ := packRep_G
  have hb_eq : b_ser = (G_ser + qX ^ 4 * G_ser) - (qX ^ 2 * G_ser + qX ^ 2 * G_ser) := by
    unfold b_ser
    have h4 : qX ^ 2 * qX ^ 2 = qX ^ 4 := by rw [← pow_add]
    calc
      (1 - qX ^ 2) ^ 2 * G_ser = (1 - 2 * qX ^ 2 + qX ^ 2 * qX ^ 2) * G_ser := by ring
      _ = (1 - 2 * qX ^ 2 + qX ^ 4) * G_ser := by rw [h4]
      _ = (G_ser + qX ^ 4 * G_ser) - (qX ^ 2 * G_ser + qX ^ 2 * G_ser) := by ring
  have hsh4_r := packRep_shift hN hGr (s := 4) (by decide)
  have hz4 : truncPack Ncut (0 * powRadix 4) = 0 := by simp [truncPack]
  rw [hz4] at hsh4_r
  have hsh4_b := boundedPack_shift hN hGb (s := 4) (by decide)
  have hsh2_r := packRep_shift hN hGr (s := 2) (by decide)
  have hz2 : truncPack Ncut (0 * powRadix 2) = 0 := by simp [truncPack]
  rw [hz2] at hsh2_r
  have hsh2_b := boundedPack_shift hN hGb (s := 2) (by decide)
  have hBPos_eq : packBPos = truncPack Ncut (gVal + truncPack Ncut (gVal * powRadix 4)) := by
    unfold packBPos
    rw [mul_add, mul_one, truncPack_eq_pow hN, truncPack_eq_pow hN, truncPack_eq_pow hN,
      ]; simp only [Nat.add_mod, Nat.mod_mod]
  have hBPos_b : BoundedPack Ncut 40000000000 packBPos := by
    rw [hBPos_eq]
    exact boundedPack_mono (by decide) (boundedPack_trunc_add hN hGb hsh4_b (by decide))
  have hBNeg_b : BoundedPack Ncut 40000000000 packBNeg :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN hsh2_b hsh2_b (by decide))
  have hpos_r : PackRep Ncut (G_ser + qX ^ 4 * G_ser) packBPos 0 := by
    rw [hBPos_eq]
    have h := packRep_add hN hGr hsh4_r hGb (boundedPack_zero hN _) hsh4_b (boundedPack_zero hN _) (by decide)
    have hz : truncPack Ncut (0 + 0) = 0 := by simp [truncPack]
    rwa [hz] at h
  have hneg_r : PackRep Ncut (qX ^ 2 * G_ser + qX ^ 2 * G_ser) packBNeg 0 := by
    have h := packRep_add hN hsh2_r hsh2_r hsh2_b (boundedPack_zero hN _) hsh2_b (boundedPack_zero hN _) (by decide)
    have hz : truncPack Ncut (0 + 0) = 0 := by simp [truncPack]
    rwa [hz] at h
  have hbr : PackRep Ncut b_ser packBPos packBNeg := by
    intro k hk
    rw [hb_eq, map_sub, hpos_r k hk, hneg_r k hk]
    have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
    rw [h0]; ring
  exact ⟨hbr, hBPos_b, hBNeg_b⟩

/-- Step 5: `PackRep Ncut J_ser jVal 0` and `BoundedPack Ncut 1 jVal`. -/
lemma packRep_J : PackRep Ncut J_ser jVal 0 ∧ BoundedPack Ncut 1 jVal := by
  have hN : Ncut ≤ 512 := by decide
  have hJfast_eq : ∀ n < Ncut, J_pred_fast n = J_pred n := by
    intro n hn
    unfold J_pred_fast J_pred
    split_ifs with hmod
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨m, _, h1, h2⟩
        exact ⟨m, by nlinarith, h1, h2⟩
      · rintro ⟨m, _, h1, h2⟩
        have hhalf : n / 2 < 200 := by unfold Ncut at hn; omega
        have hm8 : m < 8 := by nlinarith
        exact ⟨m, hm8, h1, h2⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨m, _, h1, h2⟩
        exact ⟨m, by nlinarith, h1, h2⟩
      · rintro ⟨m, _, h1, h2⟩
        have hhalf : n / 2 < 200 := by unfold Ncut at hn; omega
        have hm8 : m < 8 := by nlinarith
        exact ⟨m, hm8, h1, h2⟩
  have htree : ∀ fuel lo len, len ≤ 2 ^ fuel → lo + len ≤ Ncut →
      (∀ k < Ncut, slot (packJTree Ncut fuel lo len) k =
        if lo ≤ k ∧ k < lo + len ∧ J_pred_fast k = true then 1 else 0) ∧
      BoundedPack Ncut 1 (packJTree Ncut fuel lo len) := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo len hlen _
      have hlen1 : len = 0 ∨ len = 1 := by simp at hlen; omega
      unfold packJTree
      rcases hlen1 with rfl | rfl
      · simp only [show (0 : ℕ) ≠ 1 by omega, false_and, ↓reduceIte]
        refine ⟨fun k hk => by
          rw [slot_eq_pow 0 (by omega)]; simp only [Nat.zero_div, Nat.zero_mod]
          have hnot : ¬ (lo ≤ k ∧ k < lo + 0 ∧ J_pred_fast k = true) := by omega
          simp only [hnot, ↓reduceIte], boundedPack_zero hN 1⟩
      · simp only [true_and]
        split_ifs with hj
        · refine ⟨fun k hk => ?_, boundedPack_monomial hN lo⟩
          rw [slot_packMonomial hN hk]
          by_cases hklo : k = lo
          · subst hklo; simp only [le_refl, lt_add_iff_pos_right, Nat.zero_lt_one, hj, and_self, ↓reduceIte]
          · have hnot : ¬ (lo ≤ k ∧ k < lo + 1 ∧ J_pred_fast k = true) := by omega
            simp only [hklo, hnot, ↓reduceIte]
        · refine ⟨fun k hk => ?_, boundedPack_zero hN 1⟩
          rw [slot_eq_pow 0 (by omega)]; simp only [Nat.zero_div, Nat.zero_mod]
          have hnot : ¬ (lo ≤ k ∧ k < lo + 1 ∧ J_pred_fast k = true) := by
            rintro ⟨ha, hb, hc⟩; have hkl : k = lo := (by omega); rw [hkl] at hc; exact hj hc
          simp only [hnot, ↓reduceIte]
    | succ fuel ih =>
      intro lo len hlen hbound
      unfold packJTree
      by_cases h0 : len = 0
      · subst h0; simp only [↓reduceIte]
        refine ⟨fun k hk => by
          rw [slot_eq_pow 0 (by omega)]; simp only [Nat.zero_div, Nat.zero_mod]
          have hnot : ¬ (lo ≤ k ∧ k < lo + 0 ∧ J_pred_fast k = true) := by omega
          simp only [hnot, ↓reduceIte], boundedPack_zero hN 1⟩
      · by_cases h1 : len = 1
        · subst h1; simp only [h0, ↓reduceIte]
          by_cases hj : J_pred_fast lo = true
          · simp only [hj, ↓reduceIte]
            refine ⟨fun k hk => ?_, boundedPack_monomial hN lo⟩
            rw [slot_packMonomial hN hk]
            by_cases hklo : k = lo
            · subst hklo; simp only [le_refl, lt_add_iff_pos_right, Nat.zero_lt_one, hj, and_self, ↓reduceIte]
            · have hnot : ¬ (lo ≤ k ∧ k < lo + 1 ∧ J_pred_fast k = true) := by omega
              simp only [hklo, hnot, ↓reduceIte]
          · have hjf : J_pred_fast lo = false := Bool.eq_false_iff.mpr hj
            simp only [hjf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun k hk => ?_, boundedPack_zero hN 1⟩
            rw [slot_eq_pow 0 (by omega)]; simp only [Nat.zero_div, Nat.zero_mod]
            have hnot : ¬ (lo ≤ k ∧ k < lo + 1 ∧ J_pred_fast k = true) := by
              rintro ⟨ha, hb, hc⟩; have hkl : k = lo := (by omega); rw [hkl] at hc; exact hj hc
            simp only [hnot, ↓reduceIte]
        · simp only [h0, h1, ↓reduceIte]
          set half := len / 2
          have hlen1 : half ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
          have hlen2 : len - half ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
          have ⟨hs1, hb1⟩ := ih lo half hlen1 (by omega)
          have ⟨hs2, hb2⟩ := ih (lo + half) (len - half) hlen2 (by omega)
          have hadd_bd := boundedPack_add hN hb1 hb2 (by decide)
          have hslot : ∀ k < Ncut, slot (packJTree Ncut fuel lo half + packJTree Ncut fuel (lo + half) (len - half)) k =
              if lo ≤ k ∧ k < lo + len ∧ J_pred_fast k = true then 1 else 0 := by
            intro k hk
            rw [slot_add_of_bounded hN hb1 hb2 (by decide) k hk, hs1 k hk, hs2 k hk]
            have hlen_eq : lo + half + (len - half) = lo + len := by omega
            rw [hlen_eq]
            by_cases hJ : J_pred_fast k = true
            · simp only [hJ, and_true]
              split_ifs <;> omega
            · have hJf : J_pred_fast k = false := Bool.eq_false_iff.mpr hJ
              simp only [hJf, Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hslot, ⟨hadd_bd.1, fun k hk => by rw [hslot k hk]; split_ifs <;> omega⟩⟩
  have ⟨hs, hb⟩ := htree 10 0 Ncut (by decide) (by decide)
  rw [eq_j] at hs hb
  refine ⟨fun k hk => ?_, hb⟩
  have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
  rw [hs k hk, h0, Nat.cast_zero, sub_zero]
  unfold J_ser; rw [PowerSeries.coeff_mk, ← hJfast_eq k hk]
  have hcond : (0 ≤ k ∧ k < 0 + Ncut ∧ J_pred_fast k = true) ↔ J_pred_fast k = true := by simp [hk]
  simp only [hcond]
  cases J_pred_fast k <;> simp

/-- Step 6: Generic bridge for `packSignedPair` (covers `P_inf`, `P4_inf`, `K_ser`). -/
lemma packRep_signedPair {e1 e2 : ℕ → ℕ} {M : ℕ} (hM : 2 * M + 1 < halfRadix)
    (hge : ∀ j, j ≤ e1 j ∧ j ≤ e2 j)
    (hcut : ∀ j, M ≤ j → Ncut ≤ e1 j ∧ Ncut ≤ e2 j) :
    PackRep Ncut
      (1 + infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j))))
      (packSignedPair Ncut e1 e2 M).1 (packSignedPair Ncut e1 e2 M).2 ∧
    BoundedPack Ncut (2 * M + 1) (packSignedPair Ncut e1 e2 M).1 ∧
    BoundedPack Ncut (2 * M + 1) (packSignedPair Ncut e1 e2 M).2 := by
  have hN : Ncut ≤ 512 := by decide
  have hloop : ∀ m ≤ M,
      PackRep Ncut
        (1 + ∑ j ∈ Finset.range m, PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j)))
        (packSignedPair Ncut e1 e2 m).1 (packSignedPair Ncut e1 e2 m).2 ∧
      BoundedPack Ncut (2 * m + 1) (packSignedPair Ncut e1 e2 m).1 ∧
      BoundedPack Ncut (2 * m + 1) (packSignedPair Ncut e1 e2 m).2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.sum_range_zero, add_zero, packSignedPair, mul_zero, zero_add]
      have h1_rep : PackRep Ncut (1 : PS) 1 0 := by
        have h := packRep_monomial hN 0; simpa [packMonomial, Ncut, powRadix] using h
      have h1_bd : BoundedPack Ncut 1 1 := by
        have h := boundedPack_monomial hN 0
        have h1 : packMonomial Ncut 0 = 1 := by simp [packMonomial, Ncut, powRadix]
        rwa [h1] at h
      exact ⟨h1_rep, h1_bd, boundedPack_zero hN 1⟩
    | succ m ih =>
      intro hm
      have ⟨hr, hbp, hbm⟩ := ih (by omega)
      set p := (packSignedPair Ncut e1 e2 m).1
      set q := (packSignedPair Ncut e1 e2 m).2
      have hm1_b := boundedPack_monomial hN (e1 m)
      have hm2_b := boundedPack_monomial hN (e2 m)
      have ht_b := boundedPack_add hN hm1_b hm2_b (by decide)
      have ht_r : PackRep Ncut (qX ^ (e1 m) + qX ^ (e2 m))
          (packMonomial Ncut (e1 m) + packMonomial Ncut (e2 m)) 0 := by
        intro k hk
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [map_add, packRep_monomial hN (e1 m) k hk, packRep_monomial hN (e2 m) k hk,
          slot_add_of_bounded hN hm1_b hm2_b (by decide) k hk, h0]
        push_cast; ring
      have hBl : 2 * m + 1 + 2 < packRadix := by have := packRadix_eq_two_mul_half; omega
      unfold packSignedPair
      dsimp only
      split_ifs with hev
      · have hsign : (-1 : ℤ) ^ (m + 1) = 1 := by
          obtain ⟨r, hr_eq⟩ : ∃ r, m + 1 = 2 * r := ⟨(m + 1) / 2, by omega⟩
          rw [hr_eq, pow_mul]; norm_num
        refine ⟨fun k hk => ?_, boundedPack_mono (by omega) (boundedPack_add hN hbp ht_b hBl), boundedPack_mono (by omega) hbm⟩
        rw [Finset.sum_range_succ, ← add_assoc, map_add, hr k hk, PowerSeries.coeff_C_mul,
          hsign, one_mul, ht_r k hk, slot_add_of_bounded hN hbp ht_b hBl k hk]
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [h0]; push_cast; ring
      · have hsign : (-1 : ℤ) ^ (m + 1) = -1 := by
          obtain ⟨r, hr_eq⟩ : ∃ r, m + 1 = 2 * r + 1 := ⟨(m + 1) / 2, by omega⟩
          rw [hr_eq, pow_succ, pow_mul]; norm_num
        refine ⟨fun k hk => ?_, boundedPack_mono (by omega) hbp, boundedPack_mono (by omega) (boundedPack_add hN hbm ht_b hBl)⟩
        rw [Finset.sum_range_succ, ← add_assoc, map_add, hr k hk, PowerSeries.coeff_C_mul,
          hsign, neg_one_mul, ht_r k hk, slot_add_of_bounded hN hbm ht_b hBl k hk]
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [h0]; push_cast; ring
  have ⟨hr, hbp, hbm⟩ := hloop M le_rfl
  have hmod : EqMod (Ncut - 1)
      (1 + infSum (fun j => PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j))))
      (1 + ∑ j ∈ Finset.range M, PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j))) := by
    intro d hd
    rw [map_add, map_add]; congr 1
    unfold infSum; rw [PowerSeries.coeff_mk, map_sum]
    by_cases hMd : M ≤ d + 1
    · symm
      apply Finset.sum_subset (Finset.range_mono hMd)
      intro j _ hnot
      have hj : M ≤ j := by simp only [Finset.mem_range] at hnot; omega
      have ⟨h1, h2⟩ := hcut j hj
      rw [PowerSeries.coeff_C_mul, map_add]
      have hNpos : 1 ≤ Ncut := by decide
      have hne1 : d ≠ e1 j := by omega
      have hne2 : d ≠ e2 j := by omega
      simp [qX, PowerSeries.coeff_X_pow, hne1, hne2]
    · apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ M))
      intro j _ hnot
      have hj : d < j := by simp only [Finset.mem_range] at hnot; omega
      have ⟨h1, h2⟩ := hge j
      rw [PowerSeries.coeff_C_mul, map_add]
      have hne1 : d ≠ e1 j := by omega
      have hne2 : d ≠ e2 j := by omega
      simp [qX, PowerSeries.coeff_X_pow, hne1, hne2]
  exact ⟨packRep_of_eqMod hmod hr, hbp, hbm⟩

lemma packRep_P :
    PackRep Ncut P_inf packP.1 packP.2 ∧ BoundedPack Ncut 25 packP.1 ∧ BoundedPack Ncut 25 packP.2 := by
  rw [euler_pentagonal_P]
  exact packRep_signedPair (M := 12) (by decide)
    (fun j => by have h1 : (j + 1) * 2 ≤ (j + 1) * (3 * (j + 1) - 1) := Nat.mul_le_mul_left _ (by omega); exact ⟨by omega, by nlinarith⟩)
    (fun j hj => by
      have : 3 * (j + 1) - 1 ≥ 38 := by omega
      unfold Ncut; exact ⟨by nlinarith, by nlinarith⟩)

lemma packRep_P4 :
    PackRep Ncut P4_inf packP4.1 packP4.2 ∧ BoundedPack Ncut 19 packP4.1 ∧ BoundedPack Ncut 19 packP4.2 := by
  rw [euler_pentagonal_P4]
  exact packRep_signedPair (M := 9) (by decide)
    (fun j => by have h1 : 2 * (j + 1) * 2 ≤ 2 * (j + 1) * (3 * (j + 1) - 1) := Nat.mul_le_mul_left _ (by omega); exact ⟨by omega, by nlinarith⟩)
    (fun j hj => by
      have : 3 * (j + 1) - 1 ≥ 29 := by omega
      unfold Ncut; exact ⟨by nlinarith, by nlinarith⟩)

lemma packRep_K :
    PackRep Ncut K_ser packK.1 packK.2 ∧ BoundedPack Ncut 31 packK.1 ∧ BoundedPack Ncut 31 packK.2 := by
  unfold K_ser
  exact packRep_signedPair (M := 15) (by decide)
    (fun j => by
      have hsq : j + 1 ≤ (j + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have hsub : 2 * (j + 1) ^ 2 - (j + 1) + (j + 1) = 2 * (j + 1) ^ 2 := Nat.sub_add_cancel (by omega)
      exact ⟨by omega, by omega⟩)
    (fun j hj => by
      have h1 : 16 ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h16 : 16 * (j + 1) ≤ (j + 1) ^ 2 := by nlinarith
      have hsub : 2 * (j + 1) ^ 2 - (j + 1) + (j + 1) = 2 * (j + 1) ^ 2 := Nat.sub_add_cancel (by omega)
      unfold Ncut; exact ⟨by omega, by omega⟩)

/-- Step 7: `PackRep Ncut C1_ser packC1.1 packC1.2` and `BoundedPack Ncut 820`. -/
lemma packRep_C1 :
    PackRep Ncut C1_ser packC1.1 packC1.2 ∧ BoundedPack Ncut 820 packC1.1 ∧ BoundedPack Ncut 820 packC1.2 := by
  have hN : Ncut ≤ 512 := by decide
  have htri_cases : ∀ u : ℕ, triSign (u : ℤ) = 1 ∨ triSign (u : ℤ) = -1 := fun u => by
    unfold triSign; split_ifs <;> simp
  have hinner_loop : ∀ u ≤ 20,
      PackRep Ncut (2 * ∑ i ∈ Finset.range u, PowerSeries.C (triSign (i : ℤ)) * qX ^ (i * (i + 1) / 2))
        (packC1InnerLoop Ncut u).1 (packC1InnerLoop Ncut u).2 ∧
      BoundedPack Ncut (2 * u) (packC1InnerLoop Ncut u).1 ∧
      BoundedPack Ncut (2 * u) (packC1InnerLoop Ncut u).2 := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [Finset.sum_range_zero, mul_zero, packC1InnerLoop]
      exact ⟨fun k hk => by rw [map_zero, slot_eq_pow 0 (by omega)]; simp,
        boundedPack_zero hN 0, boundedPack_zero hN 0⟩
    | succ u ih =>
      intro hu
      have ⟨hr, hbp, hbm⟩ := ih (by omega)
      have hm_b := boundedPack_monomial hN (u * (u + 1) / 2)
      have ht_b := boundedPack_add hN hm_b hm_b (by decide)
      have ht_r : PackRep Ncut (2 * qX ^ (u * (u + 1) / 2))
          (packMonomial Ncut (u * (u + 1) / 2) + packMonomial Ncut (u * (u + 1) / 2)) 0 := by
        intro k hk
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        have h2 : (2 : PS) * qX ^ (u * (u + 1) / 2) = qX ^ (u * (u + 1) / 2) + qX ^ (u * (u + 1) / 2) := by ring
        rw [h2, map_add, packRep_monomial hN _ k hk,
          slot_add_of_bounded hN hm_b hm_b (by decide) k hk, h0]
        push_cast; ring
      have hBl : 2 * u + 2 < packRadix := by unfold packRadix; omega
      unfold packC1InnerLoop; dsimp only
      split_ifs with hs
      · refine ⟨fun k hk => ?_, boundedPack_add hN hbp ht_b hBl, boundedPack_mono (by omega) hbm⟩
        rw [Finset.sum_range_succ, mul_add, map_add, hr k hk, hs, map_one, one_mul,
          ht_r k hk, slot_add_of_bounded hN hbp ht_b hBl k hk]
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [h0]; push_cast; ring
      · have hsneg : triSign (u : ℤ) = -1 := by rcases htri_cases u with h | h; exact absurd h hs; exact h
        refine ⟨fun k hk => ?_, boundedPack_mono (by omega) hbp, boundedPack_add hN hbm ht_b hBl⟩
        rw [Finset.sum_range_succ, mul_add, map_add, hr k hk, hsneg, map_neg, map_one, neg_mul, one_mul,
          mul_neg, map_neg, ht_r k hk, slot_add_of_bounded hN hbm ht_b hBl k hk]
        have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
        rw [h0]; push_cast; ring
  have hinner : ∀ j < 20,
      PackRep Ncut (C1_inner j) (packC1Inner Ncut j).1 (packC1Inner Ncut j).2 ∧
      BoundedPack Ncut 41 (packC1Inner Ncut j).1 ∧
      BoundedPack Ncut 41 (packC1Inner Ncut j).2 := by
    intro j hj
    have ⟨hr, hbp, hbm⟩ := hinner_loop j (by omega)
    have hm_b := boundedPack_monomial hN (j * (j + 1) / 2)
    have hBl : 2 * j + 1 < packRadix := by unfold packRadix; omega
    unfold packC1Inner C1_inner; dsimp only
    split_ifs with hs
    · refine ⟨fun k hk => ?_,
        boundedPack_mono (by omega) (boundedPack_add hN hbp hm_b hBl),
        boundedPack_mono (by omega) hbm⟩
      rw [map_add, hr k hk, hs, map_one, one_mul, packRep_monomial hN _ k hk,
        slot_add_of_bounded hN hbp hm_b hBl k hk]
      have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
      rw [h0]; push_cast; ring
    · have hsneg : triSign (j : ℤ) = -1 := by rcases htri_cases j with h | h; exact absurd h hs; exact h
      refine ⟨fun k hk => ?_,
        boundedPack_mono (by omega) hbp,
        boundedPack_mono (by omega) (boundedPack_add hN hbm hm_b hBl)⟩
      rw [map_add, hr k hk, hsneg, map_neg, map_one, neg_mul, one_mul, map_neg,
        packRep_monomial hN _ k hk, slot_add_of_bounded hN hbm hm_b hBl k hk]
      have h0 : slot 0 k = 0 := by rw [slot_eq_pow 0 (by omega)]; simp
      rw [h0]; push_cast; ring
  have hloop : ∀ m ≤ 20,
      PackRep Ncut (∑ j ∈ Finset.range m, qX ^ (j * (j + 1)) * C1_inner j)
        (packC1Loop Ncut m).1 (packC1Loop Ncut m).2 ∧
      BoundedPack Ncut (41 * m) (packC1Loop Ncut m).1 ∧
      BoundedPack Ncut (41 * m) (packC1Loop Ncut m).2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.sum_range_zero, mul_zero, packC1Loop]
      exact ⟨fun k hk => by rw [map_zero, slot_eq_pow 0 (by omega)]; simp,
        boundedPack_zero hN 0, boundedPack_zero hN 0⟩
    | succ m ih =>
      intro hm
      have ⟨hr, hbp, hbm⟩ := ih (by omega)
      have ⟨hir, hibp, hibm⟩ := hinner m (by omega)
      have hsh : m * (m + 1) ≤ 512 := by nlinarith
      have hsr := packRep_shift hN hir hsh
      have hsbp := boundedPack_shift hN hibp hsh
      have hsbm := boundedPack_shift hN hibm hsh
      have hBl : 41 * m + 41 < packRadix := by unfold packRadix; omega
      unfold packC1Loop; dsimp only
      refine ⟨fun k hk => ?_,
        boundedPack_mono (by omega) (boundedPack_add hN hbp hsbp hBl),
        boundedPack_mono (by omega) (boundedPack_add hN hbm hsbm hBl)⟩
      rw [Finset.sum_range_succ, map_add, hr k hk, hsr k hk,
        slot_add_of_bounded hN hbp hsbp hBl k hk, slot_add_of_bounded hN hbm hsbm hBl k hk]
      push_cast; ring
  have ⟨hr, hbp, hbm⟩ := hloop 20 le_rfl
  rw [C1_eq_sum]
  have hmod : EqMod (Ncut - 1) (infSum (fun j => qX ^ (j * (j + 1)) * C1_inner j))
      (∑ j ∈ Finset.range 20, qX ^ (j * (j + 1)) * C1_inner j) := by
    intro d hd
    unfold infSum; rw [PowerSeries.coeff_mk, map_sum]
    by_cases h20 : 20 ≤ d + 1
    · symm
      apply Finset.sum_subset (Finset.range_mono h20)
      intro j _ hnot
      have hj : 20 ≤ j := by simp only [Finset.mem_range] at hnot; omega
      have hgt : d < j * (j + 1) := by unfold Ncut at hd; nlinarith
      exact coeff_X_pow_mul_zero _ hgt
    · apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ 20))
      intro j _ hnot
      have hj : d < j := by simp only [Finset.mem_range] at hnot; omega
      have hgt : d < j * (j + 1) := by nlinarith
      exact coeff_X_pow_mul_zero _ hgt
  exact ⟨packRep_of_eqMod hmod hr, hbp, hbm⟩

/-- Step 8: Assemble `PackRep Ncut H1_ser packH1Pos packH1Neg` and conclude for ALL `n : ℕ`! -/
lemma packRep_H1 :
    PackRep Ncut H1_ser packH1Pos packH1Neg ∧
    BoundedPack Ncut (halfRadix - 1) packH1Pos ∧
    BoundedPack Ncut (halfRadix - 1) packH1Neg := by
  have hN : Ncut ≤ 512 := by decide
  have ⟨hbr, hbpb, hbnb⟩ := packRep_b
  have ⟨hJr, hJb⟩ := packRep_J
  have ⟨hPr, hPpb, hPnb⟩ := packRep_P
  have ⟨hP4r, hP4pb, hP4nb⟩ := packRep_P4
  have ⟨hKr, hKpb, hKnb⟩ := packRep_K
  have ⟨hC1r, hC1pb, hC1nb⟩ := packRep_C1
  -- `J_ser ^ 2`
  have hJ2r : PackRep Ncut (J_ser ^ 2) packJ2 0 := by
    rw [sq]; exact packRep_mul_pos hN hJr hJr hJb (boundedPack_zero hN _) hJb (by decide)
  have hJ2b : BoundedPack Ncut 400 packJ2 :=
    boundedPack_mono (by decide) (boundedPack_trunc_mul hN hJb hJb (by decide))
  -- `b_ser * J_ser ^ 2`
  have hBJr : PackRep Ncut (b_ser * J_ser ^ 2) packBJPos packBJNeg :=
    packRep_mul_pos hN hbr hJ2r hbpb hbnb hJ2b (by decide)
  have hBJpb : BoundedPack Ncut (Ncut * 40000000000 * 400) packBJPos :=
    boundedPack_trunc_mul hN hbpb hJ2b (by decide)
  have hBJnb : BoundedPack Ncut (Ncut * 40000000000 * 400) packBJNeg :=
    boundedPack_trunc_mul hN hbnb hJ2b (by decide)
  -- `P4_inf ^ 2`
  have hP4Sqr : PackRep Ncut (P4_inf ^ 2) packP4SqPos packP4SqNeg := by
    rw [sq]; exact packRep_mul hN hP4r hP4r hP4pb hP4nb hP4pb hP4nb (by decide)
  have hP4Sqpb : BoundedPack Ncut (2 * (Ncut * 19 * 19)) packP4SqPos :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN
      (boundedPack_trunc_mul hN hP4pb hP4pb (by decide))
      (boundedPack_trunc_mul hN hP4nb hP4nb (by decide)) (by decide))
  have hP4Sqnb : BoundedPack Ncut (2 * (Ncut * 19 * 19)) packP4SqNeg :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN
      (boundedPack_trunc_mul hN hP4pb hP4nb (by decide))
      (boundedPack_trunc_mul hN hP4nb hP4pb (by decide)) (by decide))
  -- `P4_inf ^ 2 * K_ser`
  have hP4Kr : PackRep Ncut (P4_inf ^ 2 * K_ser) packP4KPos packP4KNeg :=
    packRep_mul hN hP4Sqr hKr hP4Sqpb hP4Sqnb hKpb hKnb (by decide)
  have hP4Kpb : BoundedPack Ncut (2 * (Ncut * (2 * (Ncut * 19 * 19)) * 31)) packP4KPos :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN
      (boundedPack_trunc_mul hN hP4Sqpb hKpb (by decide))
      (boundedPack_trunc_mul hN hP4Sqnb hKnb (by decide)) (by decide))
  have hP4Knb : BoundedPack Ncut (2 * (Ncut * (2 * (Ncut * 19 * 19)) * 31)) packP4KNeg :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN
      (boundedPack_trunc_mul hN hP4Sqpb hKnb (by decide))
      (boundedPack_trunc_mul hN hP4Sqnb hKpb (by decide)) (by decide))
  -- `P_inf * C1_ser`
  have hPC1r : PackRep Ncut (P_inf * C1_ser) packPC1Pos packPC1Neg :=
    packRep_mul hN hPr hC1r hPpb hPnb hC1pb hC1nb (by decide)
  have hPC1pb : BoundedPack Ncut (2 * (Ncut * 25 * 820)) packPC1Pos :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN
      (boundedPack_trunc_mul hN hPpb hC1pb (by decide))
      (boundedPack_trunc_mul hN hPnb hC1nb (by decide)) (by decide))
  have hPC1nb : BoundedPack Ncut (2 * (Ncut * 25 * 820)) packPC1Neg :=
    boundedPack_mono (by decide) (boundedPack_trunc_add hN
      (boundedPack_trunc_mul hN hPpb hC1nb (by decide))
      (boundedPack_trunc_mul hN hPnb hC1pb (by decide)) (by decide))
  -- Combine into `H1_ser = b_ser * J_ser ^ 2 + P4_inf ^ 2 * K_ser - P_inf * C1_ser`
  have hSum1r := packRep_add hN hBJr hP4Kr hBJpb hBJnb hP4Kpb hP4Knb (by decide)
  have hSum1pb := boundedPack_trunc_add hN hBJpb hP4Kpb (by decide)
  have hSum1nb := boundedPack_trunc_add hN hBJnb hP4Knb (by decide)
  have hH1r := packRep_sub hN hSum1r hPC1r hSum1pb hSum1nb hPC1pb hPC1nb (by decide)
  have hH1pb := boundedPack_trunc_add hN hSum1pb hPC1nb (by decide)
  have hH1nb := boundedPack_trunc_add hN hSum1nb hPC1pb (by decide)
  rw [← H1_decomposition] at hH1r
  exact ⟨hH1r, boundedPack_mono (by decide) hH1pb, boundedPack_mono (by decide) hH1nb⟩

/-- Every coefficient of `H1_ser` is nonnegative for all `n : ℕ`! -/
theorem H1_coeff_nonneg_all (n : ℕ) : 0 ≤ PowerSeries.coeff n H1_ser := by
  by_cases hn : n < Ncut
  · have ⟨hrep, hpb, hnb⟩ := packRep_H1
    have hle := slot_le_of_checkGeFast (by decide) hpb hnb check_h1 n hn
    rw [hrep n hn]; omega
  · have ⟨hbr, hbpb, hbnb⟩ := packRep_b
    have hN : Ncut ≤ 512 := by decide
    have hb0 : 0 ≤ PowerSeries.coeff 0 b_ser := by
      rw [hbr 0 (by decide)]
      have := of_decide_eq_true check_b0
      omega
    have hb_neg : -8 ≤ ∑ m ∈ Finset.Icc 1 23, min 0 (PowerSeries.coeff m b_ser) := by
      have hsum_eq : ∀ r ≤ 23,
          negMassSum packBPos packBNeg r =
            ∑ m ∈ Finset.Icc 1 r, min 0 (PowerSeries.coeff m b_ser) := by
        intro r
        induction r with
        | zero => intro _; simp [negMassSum]
        | succ r ih =>
          intro hr
          unfold negMassSum
          rw [ih (by omega), ← hbr (r + 1) (by unfold Ncut; omega)]
          have hmem : r + 1 ∉ Finset.Icc 1 r := by simp
          have hins : insert (r + 1) (Finset.Icc 1 r) = Finset.Icc 1 (r + 1) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [← hins, Finset.sum_insert hmem, add_comm]
      rw [← hsum_eq 23 le_rfl]
      exact of_decide_eq_true check_b_neg_mass
    have hb_mid : ∀ m, 24 ≤ m → m < 70 → 0 ≤ PowerSeries.coeff m b_ser := by
      have hbp_sh : BoundedPack 46 (halfRadix - 1) (truncPack 46 (packBPos / powRadix 24)) := by
        refine ⟨truncPack_lt (by decide) _, fun k hk => ?_⟩
        rw [slot_truncPack (by decide) hk, slot_div_powRadix _ (by decide) (by omega)]
        exact le_trans (hbpb.2 (24 + k) (by unfold Ncut; omega)) (by decide)
      have hbn_sh : BoundedPack 46 (halfRadix - 1) (truncPack 46 (packBNeg / powRadix 24)) := by
        refine ⟨truncPack_lt (by decide) _, fun k hk => ?_⟩
        rw [slot_truncPack (by decide) hk, slot_div_powRadix _ (by decide) (by omega)]
        exact le_trans (hbnb.2 (24 + k) (by unfold Ncut; omega)) (by decide)
      intro m hm1 hm2
      have hle := slot_le_of_checkGeFast (by decide) hbp_sh hbn_sh check_b_mid (m - 24) (by omega)
      rw [slot_truncPack (by decide) (by omega), slot_truncPack (by decide) (by omega),
        slot_div_powRadix _ (by decide) (by omega), slot_div_powRadix _ (by decide) (by omega)] at hle
      have hadd : 24 + (m - 24) = m := by omega
      rw [hadd] at hle
      rw [hbr m (by unfold Ncut; omega)]
      omega
    exact H1_coeff_nonneg_of_ge_400 hb0 hb_neg hb_mid (by unfold Ncut at hn; omega)

end Tripod
