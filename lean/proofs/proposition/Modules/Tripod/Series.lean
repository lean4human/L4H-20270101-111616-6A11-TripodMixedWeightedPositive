import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Tripod

noncomputable abbrev PS := PowerSeries ℤ

noncomputable def qX : PS := PowerSeries.X

/-- Formal geometric series `1 / (1 - s * X^k)`. Matches `Target.tripodGeometric` definitionally. -/
noncomputable def geom (sign : ℤ) (step : ℕ) : PS :=
  PowerSeries.mk fun t => if step ∣ t then sign ^ (t / step) else 0

/-- Coefficient agreement through degree `N`. -/
def EqMod (N : ℕ) (f g : PS) : Prop :=
  ∀ d ≤ N, PowerSeries.coeff d f = PowerSeries.coeff d g

lemma eqMod_refl (N : ℕ) (f : PS) : EqMod N f f := fun _ _ => rfl

lemma eqMod_symm {N : ℕ} {f g : PS} (h : EqMod N f g) : EqMod N g f :=
  fun d hd => (h d hd).symm

lemma eqMod_trans {N : ℕ} {f g h : PS} (h1 : EqMod N f g) (h2 : EqMod N g h) : EqMod N f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

lemma eqMod_mono {M N : ℕ} {f g : PS} (hMN : M ≤ N) (h : EqMod N f g) : EqMod M f g :=
  fun d hd => h d (le_trans hd hMN)

lemma eq_of_eqMod {f g : PS} (h : ∀ N, EqMod N f g) : f = g :=
  PowerSeries.ext fun d => h d d le_rfl

lemma eqMod_add {N : ℕ} {f1 f2 g1 g2 : PS}
    (hf : EqMod N f1 f2) (hg : EqMod N g1 g2) : EqMod N (f1 + g1) (f2 + g2) := by
  intro d hd
  simp only [map_add, hf d hd, hg d hd]

lemma eqMod_sub {N : ℕ} {f1 f2 g1 g2 : PS}
    (hf : EqMod N f1 f2) (hg : EqMod N g1 g2) : EqMod N (f1 - g1) (f2 - g2) := by
  intro d hd
  simp only [map_sub, hf d hd, hg d hd]

lemma eqMod_neg {N : ℕ} {f g : PS} (h : EqMod N f g) : EqMod N (-f) (-g) := by
  intro d hd
  simp only [map_neg, h d hd]

lemma eqMod_mul {N : ℕ} {f1 f2 g1 g2 : PS}
    (hf : EqMod N f1 f2) (hg : EqMod N g1 g2) : EqMod N (f1 * g1) (f2 * g2) := by
  intro d hd
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  have h1 : p.1 ≤ N := by omega
  have h2 : p.2 ≤ N := by omega
  rw [hf p.1 h1, hg p.2 h2]

lemma eqMod_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → PS)
    (h : ∀ i ∈ s, EqMod N (f i) (g i)) :
    EqMod N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d hd
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi d hd

lemma eqMod_prod {ι : Type*} [DecidableEq ι] {N : ℕ} (s : Finset ι) (f g : ι → PS)
    (h : ∀ i ∈ s, EqMod N (f i) (g i)) :
    EqMod N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => exact eqMod_refl N 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeff_mul_zero_of_left {N : ℕ} {f g : PS}
    (hf : ∀ d ≤ N, PowerSeries.coeff d f = 0) :
    ∀ d ≤ N, PowerSeries.coeff d (f * g) = 0 := by
  intro d hd
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), zero_mul]

lemma coeff_mul_zero_of_right {N : ℕ} {f g : PS}
    (hg : ∀ d ≤ N, PowerSeries.coeff d g = 0) :
    ∀ d ≤ N, PowerSeries.coeff d (f * g) = 0 := by
  rw [mul_comm]
  exact coeff_mul_zero_of_left hg

lemma coeff_pow_zero_of_coeff_zero {z : PS} (hz : PowerSeries.coeff 0 z = 0) :
    ∀ n d, d < n → PowerSeries.coeff d (z ^ n) = 0 := by
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ n ih =>
    intro d hd
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, hz, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

lemma coeff_X_pow_mul_zero {k d : ℕ} (f : PS) (h : d < k) :
    PowerSeries.coeff d (qX ^ k * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  have hne : p.1 ≠ k := by omega
  simp [qX, PowerSeries.coeff_X_pow, hne]

lemma coeff_mul_X_pow_zero {k d : ℕ} (f : PS) (h : d < k) :
    PowerSeries.coeff d (f * qX ^ k) = 0 := by
  rw [mul_comm]
  exact coeff_X_pow_mul_zero f h

lemma eqMod_cancel_left {N : ℕ} {u f g : PS}
    (hu : PowerSeries.coeff 0 u = 1) (h : EqMod N (u * f) (u * g)) :
    EqMod N f g := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have h0 : PowerSeries.coeff d (u * (f - g)) = 0 := by
      rw [mul_sub, map_sub, h d hd, sub_self]
    rw [PowerSeries.coeff_mul] at h0
    have hmem : (0, d) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr (zero_add d)
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    have hrest : ∑ x ∈ (Finset.antidiagonal d).erase (0, d),
        PowerSeries.coeff x.1 u * PowerSeries.coeff x.2 (f - g) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp1 : p ≠ (0, d) := (Finset.mem_erase.mp hp).1
      have hp2 : p.1 + p.2 = d := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hlt : p.2 < d := by
        rcases p with ⟨a, b⟩
        dsimp only at hp1 hp2 ⊢
        by_contra hge
        have hb : b = d := by omega
        have ha : a = 0 := by omega
        exact hp1 (Prod.ext ha hb)
      have heq := ih p.2 hlt (le_trans (le_of_lt hlt) hd)
      rw [map_sub, heq, sub_self, mul_zero]
    rw [hrest, add_zero, hu, one_mul, map_sub] at h0
    exact sub_eq_zero.mp h0

lemma mul_left_cancel_unit {u f g : PS} (hu : PowerSeries.coeff 0 u = 1)
    (h : u * f = u * g) : f = g :=
  eq_of_eqMod fun N => eqMod_cancel_left hu (fun d _ => by rw [h])

lemma coeff_one_sub_mul_X_pow (s : ℤ) (k : ℕ) (hk : 0 < k) (d : ℕ) :
    PowerSeries.coeff d (1 - PowerSeries.C s * qX ^ k) =
      if d = 0 then 1 else if d = k then -s else 0 := by
  simp only [map_sub, PowerSeries.coeff_one, qX, PowerSeries.coeff_C_mul_X_pow]
  split_ifs <;> omega

lemma one_sub_mul_geom (s : ℤ) (k : ℕ) (hk : 0 < k) :
    (1 - PowerSeries.C s * qX ^ k) * geom s k = 1 := by
  apply PowerSeries.ext
  intro d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff d (PowerSeries.C s * qX ^ k * geom s k) =
      if k ≤ d then s * PowerSeries.coeff (d - k) (geom s k) else 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, qX, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> ring
  rw [hmul]
  simp only [geom, PowerSeries.coeff_mk]
  by_cases hd0 : d = 0
  · subst hd0
    have hnk : ¬ k ≤ 0 := by omega
    simp [hnk]
  · simp only [hd0, ↓reduceIte]
    by_cases hkd : k ≤ d
    · simp only [hkd, ↓reduceIte]
      have hdiv : k ∣ d ↔ k ∣ (d - k) := by
        constructor
        · rintro ⟨m, hm⟩
          refine ⟨m - 1, ?_⟩
          have hm1 : 1 ≤ m := by
            cases m with
            | zero => simp at hm; omega
            | succ _ => omega
          rw [hm, Nat.mul_sub_left_distrib, mul_one]
        · rintro ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          rw [mul_add, mul_one, ← hm, Nat.sub_add_cancel hkd]
      by_cases hdvd : k ∣ d
      · have hdvd' : k ∣ (d - k) := hdiv.mp hdvd
        simp only [hdvd, hdvd', ↓reduceIte]
        have hq : d / k = (d - k) / k + 1 := by
          rcases hdvd' with ⟨m, hm⟩
          have hd_eq : d = k * (m + 1) := by
            rw [mul_add, mul_one, ← hm, Nat.sub_add_cancel hkd]
          rw [hm, hd_eq, Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk]
        rw [hq, pow_succ']
        ring
      · have hdvd' : ¬ k ∣ (d - k) := fun h => hdvd (hdiv.mpr h)
        simp [hdvd, hdvd']
    · simp only [hkd, ↓reduceIte, sub_zero]
      have hndvd : ¬ k ∣ d := by
        rintro ⟨m, hm⟩
        cases m with
        | zero => simp at hm; exact hd0 hm
        | succ m =>
          have : k ≤ d := by
            rw [hm, mul_add, mul_one]
            exact Nat.le_add_left k (k * m)
          exact hkd this
      simp [hndvd]

lemma geom_mul_one_sub (s : ℤ) (k : ℕ) (hk : 0 < k) :
    geom s k * (1 - PowerSeries.C s * qX ^ k) = 1 := by
  rw [mul_comm]
  exact one_sub_mul_geom s k hk

lemma coeff_zero_geom (s : ℤ) (k : ℕ) : PowerSeries.coeff 0 (geom s k) = 1 := by
  simp [geom]

lemma eqMod_geom_one (s : ℤ) (k N : ℕ) (h : N < k) : EqMod N (geom s k) 1 := by
  intro d hd
  simp only [geom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · simp only [hd0, ↓reduceIte]
    have hndvd : ¬ k ∣ d := by
      rintro ⟨m, hm⟩
      cases m with
      | zero => simp at hm; exact hd0 hm
      | succ m =>
        have : k ≤ d := by rw [hm, mul_add, mul_one]; exact Nat.le_add_left k (k * m)
        omega
    simp [hndvd]

lemma eqMod_one_sub_X_pow_one (s : ℤ) (k N : ℕ) (h : N < k) :
    EqMod N (1 - PowerSeries.C s * qX ^ k) 1 := by
  intro d hd
  rw [coeff_one_sub_mul_X_pow s k (by omega) d, PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hne : d ≠ k := by omega
    simp [hd0, hne]

/-! Infinite products in `PowerSeries ℤ` -/

def ProdStable (f : ℕ → PS) : Prop :=
  ∀ j, EqMod j (f j) 1

noncomputable def infProd (f : ℕ → PS) : PS :=
  PowerSeries.mk fun d => PowerSeries.coeff d (∏ j ∈ Finset.range (d + 1), f j)

lemma prod_range_eqMod_of_ge {f : ℕ → PS} {N M K : ℕ}
    (hMK : M ≤ K) (h1 : ∀ j, M ≤ j → j < K → EqMod N (f j) 1) :
    EqMod N (∏ j ∈ Finset.range K, f j) (∏ j ∈ Finset.range M, f j) := by
  induction K with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; exact eqMod_refl N _
  | succ K ih =>
    by_cases hMK' : M ≤ K
    · rw [Finset.prod_range_succ]
      have hstep := eqMod_mul (ih hMK' (fun j hj1 hj2 => h1 j hj1 (Nat.lt_succ_of_lt hj2)))
        (h1 K hMK' (Nat.lt_succ_self K))
      simpa only [mul_one] using hstep
    · have hM : M = K + 1 := by omega
      subst hM; exact eqMod_refl N _

lemma infProd_eqMod_prod_range {f : ℕ → PS} (hf : ProdStable f) {N M : ℕ} (hNM : N ≤ M) :
    EqMod N (infProd f) (∏ j ∈ Finset.range M, f j) := by
  intro d hd
  simp only [infProd, PowerSeries.coeff_mk]
  by_cases hdm : d + 1 ≤ M
  · exact (prod_range_eqMod_of_ge hdm
      (fun j hj _ => eqMod_mono (by omega) (hf j)) d le_rfl).symm
  · have hMd : M ≤ d + 1 := by omega
    exact prod_range_eqMod_of_ge hMd
      (fun j hj _ => eqMod_mono (by omega) (hf j)) d le_rfl

lemma coeff_zero_infProd {f : ℕ → PS} (hf : ProdStable f) :
    PowerSeries.coeff 0 (infProd f) = 1 := by
  have h := infProd_eqMod_prod_range hf (N := 0) (M := 0) le_rfl 0 le_rfl
  simpa using h

lemma prodStable_mul {f g : ℕ → PS} (hf : ProdStable f) (hg : ProdStable g) :
    ProdStable (fun j => f j * g j) := by
  intro j
  simpa only [mul_one] using eqMod_mul (hf j) (hg j)

lemma prodStable_shift {f : ℕ → PS} (hf : ProdStable f) (m : ℕ) :
    ProdStable (fun j => f (j + m)) :=
  fun j => eqMod_mono (by omega) (hf (j + m))

lemma infProd_mul {f g : ℕ → PS} (hf : ProdStable f) (hg : ProdStable g) :
    infProd f * infProd g = infProd (fun j => f j * g j) := by
  apply eq_of_eqMod
  intro N
  have h1 := infProd_eqMod_prod_range hf (N := N) (M := N) le_rfl
  have h2 := infProd_eqMod_prod_range hg (N := N) (M := N) le_rfl
  have h3 := infProd_eqMod_prod_range (prodStable_mul hf hg) (N := N) (M := N) le_rfl
  have hm := eqMod_mul h1 h2
  rw [← Finset.prod_mul_distrib] at hm
  exact eqMod_trans hm (eqMod_symm h3)

lemma infProd_eq_one {f : ℕ → PS} (hf : ∀ j, f j = 1) : infProd f = 1 := by
  apply PowerSeries.ext
  intro d
  simp [infProd, hf]

lemma infProd_mul_inv {f g : ℕ → PS} (hf : ProdStable f) (hg : ProdStable g)
    (hfg : ∀ j, f j * g j = 1) :
    infProd f * infProd g = 1 := by
  rw [infProd_mul hf hg, infProd_eq_one hfg]

lemma infProd_split {f : ℕ → PS} (hf : ProdStable f) (m : ℕ) :
    infProd f = (∏ j ∈ Finset.range m, f j) * infProd (fun j => f (j + m)) := by
  apply eq_of_eqMod
  intro N
  have hL := infProd_eqMod_prod_range hf (N := N) (M := m + N) (by omega)
  have hR := infProd_eqMod_prod_range (prodStable_shift hf m) (N := N) (M := N) le_rfl
  have hprod : (∏ j ∈ Finset.range (m + N), f j) =
      (∏ j ∈ Finset.range m, f j) * (∏ j ∈ Finset.range N, f (j + m)) := by
    rw [Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [add_comm]
  rw [hprod] at hL
  exact eqMod_trans hL (eqMod_symm (eqMod_mul (eqMod_refl N _) hR))

lemma infProd_cons {f : ℕ → PS} (hf : ProdStable f) :
    infProd f = f 0 * infProd (fun j => f (j + 1)) := by
  simpa using infProd_split hf 1

lemma infProd_even_odd {f : ℕ → PS} (hf : ProdStable f) :
    infProd f = infProd (fun j => f (2 * j)) * infProd (fun j => f (2 * j + 1)) := by
  have he : ProdStable (fun j => f (2 * j)) := fun j => eqMod_mono (by omega) (hf (2 * j))
  have ho : ProdStable (fun j => f (2 * j + 1)) := fun j => eqMod_mono (by omega) (hf (2 * j + 1))
  apply eq_of_eqMod
  intro N
  have hsplit : ∀ M, (∏ j ∈ Finset.range (2 * M), f j) =
      (∏ j ∈ Finset.range M, f (2 * j)) * (∏ j ∈ Finset.range M, f (2 * j + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, Finset.prod_range_succ]
      ring
  have hL := infProd_eqMod_prod_range hf (N := N) (M := 2 * N) (by omega)
  have hE := infProd_eqMod_prod_range he (N := N) (M := N) le_rfl
  have hO := infProd_eqMod_prod_range ho (N := N) (M := N) le_rfl
  rw [hsplit N] at hL
  exact eqMod_trans hL (eqMod_symm (eqMod_mul hE hO))

/-! Infinite sums in `PowerSeries ℤ` -/

def SumStable (g : ℕ → PS) : Prop :=
  ∀ j d, d < j → PowerSeries.coeff d (g j) = 0

noncomputable def infSum (g : ℕ → PS) : PS :=
  PowerSeries.mk fun d => ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (g j)

lemma infSum_eqMod_sum_range {g : ℕ → PS} (hg : SumStable g) {N M : ℕ} (hNM : N + 1 ≤ M) :
    EqMod N (infSum g) (∑ j ∈ Finset.range M, g j) := by
  intro d hd
  simp only [infSum, PowerSeries.coeff_mk, map_sum]
  apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ M))
  intro j hj hj'
  simp only [Finset.mem_range] at hj hj'
  exact hg j d (by omega)

lemma sumStable_add {g h : ℕ → PS} (hg : SumStable g) (hh : SumStable h) :
    SumStable (fun j => g j + h j) := by
  intro j d hdj
  simp [hg j d hdj, hh j d hdj]

lemma sumStable_sub {g h : ℕ → PS} (hg : SumStable g) (hh : SumStable h) :
    SumStable (fun j => g j - h j) := by
  intro j d hdj
  simp [hg j d hdj, hh j d hdj]

lemma sumStable_mul_left (c : PS) {g : ℕ → PS} (hg : SumStable g) :
    SumStable (fun j => c * g j) := by
  intro j d hdj
  rcases j with _ | j
  · omega
  · exact coeff_mul_zero_of_right (N := d) (fun t ht => hg (j + 1) t (by omega)) d le_rfl

lemma sumStable_mul_right (c : PS) {g : ℕ → PS} (hg : SumStable g) :
    SumStable (fun j => g j * c) := by
  simpa only [mul_comm] using sumStable_mul_left c hg

lemma sumStable_shift {g : ℕ → PS} (hg : SumStable g) :
    SumStable (fun j => g (j + 1)) :=
  fun j d hdj => hg (j + 1) d (by omega)

lemma infSum_congr {g h : ℕ → PS} (hgh : ∀ j, g j = h j) : infSum g = infSum h := by
  apply PowerSeries.ext
  intro d
  simp [infSum, hgh]

lemma infSum_add {g h : ℕ → PS} : infSum (fun j => g j + h j) = infSum g + infSum h := by
  apply PowerSeries.ext
  intro d
  simp [infSum, Finset.sum_add_distrib]

lemma infSum_sub {g h : ℕ → PS} : infSum (fun j => g j - h j) = infSum g - infSum h := by
  apply PowerSeries.ext
  intro d
  simp [infSum, Finset.sum_sub_distrib]

lemma infSum_mul_left (c : PS) {g : ℕ → PS} (hg : SumStable g) :
    c * infSum g = infSum (fun j => c * g j) := by
  apply eq_of_eqMod
  intro N
  have h1 := infSum_eqMod_sum_range hg (N := N) (M := N + 1) le_rfl
  have h2 := infSum_eqMod_sum_range (sumStable_mul_left c hg) (N := N) (M := N + 1) le_rfl
  have hm := eqMod_mul (eqMod_refl N c) h1
  rw [Finset.mul_sum] at hm
  exact eqMod_trans hm (eqMod_symm h2)

lemma infSum_mul_right (c : PS) {g : ℕ → PS} (hg : SumStable g) :
    infSum g * c = infSum (fun j => g j * c) := by
  rw [mul_comm, infSum_mul_left c hg]
  exact infSum_congr fun j => mul_comm c (g j)

lemma infSum_cons {g : ℕ → PS} (hg : SumStable g) :
    infSum g = g 0 + infSum (fun j => g (j + 1)) := by
  apply eq_of_eqMod
  intro N
  have hL := infSum_eqMod_sum_range hg (N := N) (M := N + 2) (by omega)
  have hR := infSum_eqMod_sum_range (sumStable_shift hg) (N := N) (M := N + 1) le_rfl
  rw [Finset.sum_range_succ'] at hL
  rw [add_comm] at hL
  exact eqMod_trans hL (eqMod_symm (eqMod_add (eqMod_refl N (g 0)) hR))

lemma infSum_telescope {u : ℕ → PS} {L : PS}
    (hu : ∀ j, EqMod j (u j) L) :
    infSum (fun j => u j - u (j + 1)) = u 0 - L := by
  apply PowerSeries.ext
  intro d
  simp only [infSum, PowerSeries.coeff_mk, map_sub]
  have htel : ∀ M, ∑ j ∈ Finset.range M, (PowerSeries.coeff d (u j) - PowerSeries.coeff d (u (j + 1))) =
      PowerSeries.coeff d (u 0) - PowerSeries.coeff d (u M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel (d + 1), hu (d + 1) d (by omega)]

lemma infSum_swap {f : ℕ → ℕ → PS} :
    infSum (fun i => infSum (fun j => f i j)) = infSum (fun j => infSum (fun i => f i j)) := by
  apply PowerSeries.ext
  intro d
  simp only [infSum, PowerSeries.coeff_mk]
  rw [Finset.sum_comm]

/-! Standard q-Pochhammer products, Cauchy, and q-Gauss -/

noncomputable def qPoch (a : PS) (step : ℕ) (m : ℕ) : PS :=
  ∏ j ∈ Finset.range m, (1 - a * qX ^ (step * j))

noncomputable def qPochInf (a : PS) (step : ℕ) : PS :=
  infProd (fun j => 1 - a * qX ^ (step * j))

lemma coeff_zero_one_sub_mul_X_pow {a : PS} (ha : PowerSeries.coeff 0 a = 0) (k : ℕ) :
    PowerSeries.coeff 0 (1 - a * qX ^ k) = 1 := by
  rw [map_sub, PowerSeries.coeff_one]; simp only [↓reduceIte]
  have : PowerSeries.coeff 0 (a * qX ^ k) = 0 := by
    rw [PowerSeries.coeff_mul]
    simp [ha]
  rw [this, sub_zero]

lemma eqMod_one_sub_a_X_pow {a : PS} (ha : PowerSeries.coeff 0 a = 0) (k : ℕ) :
    EqMod k (1 - a * qX ^ k) 1 := by
  intro d hd
  rw [map_sub, PowerSeries.coeff_one]
  by_cases hdk : d < k
  · rw [coeff_mul_X_pow_zero a hdk, sub_zero]
  · have hdeq : d = k := by omega
    subst hdeq
    rw [PowerSeries.coeff_mul]
    have h0 : ∑ x ∈ Finset.antidiagonal d, PowerSeries.coeff x.1 a * PowerSeries.coeff x.2 (qX ^ d) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.2 = d
      · have hp1 : p.1 = 0 := by omega
        rw [hp1, ha, zero_mul]
      · simp [qX, PowerSeries.coeff_X_pow, hp2]
    rw [h0, sub_zero]

lemma prodStable_qPoch {a : PS} (ha : PowerSeries.coeff 0 a = 0) {step : ℕ} (hstep : 1 ≤ step) :
    ProdStable (fun j => 1 - a * qX ^ (step * j)) := by
  intro j
  exact eqMod_mono (by nlinarith) (eqMod_one_sub_a_X_pow ha (step * j))

lemma coeff_zero_qPoch (a : PS) (step m : ℕ) (ha : PowerSeries.coeff 0 a = 0) :
    PowerSeries.coeff 0 (qPoch a step m) = 1 := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [qPoch, Finset.prod_range_succ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    have h1 : PowerSeries.coeff 0 (1 - a * qX ^ (step * m)) = 1 := coeff_zero_one_sub_mul_X_pow ha _
    change PowerSeries.coeff 0 (qPoch a step m) * PowerSeries.coeff 0 (1 - a * qX ^ (step * m)) = 1
    rw [ih, h1, one_mul]

lemma coeff_zero_qPochInf {a : PS} (ha : PowerSeries.coeff 0 a = 0) {step : ℕ} (hstep : 1 ≤ step) :
    PowerSeries.coeff 0 (qPochInf a step) = 1 :=
  coeff_zero_infProd (prodStable_qPoch ha hstep)

lemma qPochInf_cons {a : PS} (ha : PowerSeries.coeff 0 a = 0) {step : ℕ} (hstep : 1 ≤ step) :
    qPochInf a step = (1 - a) * qPochInf (a * qX ^ step) step := by
  unfold qPochInf
  rw [infProd_cons (prodStable_qPoch ha hstep)]
  simp only [mul_zero, pow_zero, mul_one]
  congr 1
  apply PowerSeries.ext
  intro d
  simp only [infProd, PowerSeries.coeff_mk]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hexp : step * (j + 1) = step + step * j := by ring
  rw [hexp, pow_add, mul_assoc]

lemma qPochInf_split {a : PS} (ha : PowerSeries.coeff 0 a = 0) {step : ℕ} (hstep : 1 ≤ step) (m : ℕ) :
    qPochInf a step = qPoch a step m * qPochInf (a * qX ^ (step * m)) step := by
  unfold qPochInf qPoch
  rw [infProd_split (prodStable_qPoch ha hstep) m]
  congr 1
  apply PowerSeries.ext
  intro d
  simp only [infProd, PowerSeries.coeff_mk]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hexp : step * (j + m) = step * m + step * j := by ring
  rw [hexp, pow_add, mul_assoc]

noncomputable def invQPochMon (s : ℤ) (c step m : ℕ) : PS :=
  ∏ j ∈ Finset.range m, geom s (c + step * j)

lemma qPoch_mul_invQPochMon (s : ℤ) (c step m : ℕ) (hc : 1 ≤ c) :
    qPoch (PowerSeries.C s * qX ^ c) step m * invQPochMon s c step m = 1 := by
  unfold qPoch invQPochMon
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  rw [mul_assoc, ← pow_add]
  exact one_sub_mul_geom s (c + step * j) (by omega)

noncomputable def invQPochInfMon (s : ℤ) (c step : ℕ) : PS :=
  infProd (fun j => geom s (c + step * j))

lemma prodStable_invQPochMon (s : ℤ) {c step : ℕ} (hc : 1 ≤ c) (hstep : 1 ≤ step) :
    ProdStable (fun j => geom s (c + step * j)) :=
  fun j => eqMod_geom_one s (c + step * j) j (by nlinarith)

lemma qPochInf_mul_invQPochInfMon (s : ℤ) {c step : ℕ} (hc : 1 ≤ c) (hstep : 1 ≤ step) :
    qPochInf (PowerSeries.C s * qX ^ c) step * invQPochInfMon s c step = 1 := by
  have ha : PowerSeries.coeff 0 (PowerSeries.C s * qX ^ c) = 0 := by
    simp [qX, show (0 : ℕ) ≠ c by omega]
  unfold qPochInf invQPochInfMon
  apply infProd_mul_inv (prodStable_qPoch ha hstep) (prodStable_invQPochMon s hc hstep)
  intro j
  rw [mul_assoc, ← pow_add]
  exact one_sub_mul_geom s (c + step * j) (by omega)

/-- Cauchy's `q`-binomial theorem in `PowerSeries ℤ`. -/
theorem cauchy_qbinomial (a z : PS) (hz : PowerSeries.coeff 0 z = 0)
    {step : ℕ} (hstep : 1 ≤ step) :
    qPochInf z step *
      infSum (fun n => qPoch a step n * invQPochMon 1 step step n * z ^ n) =
      qPochInf (a * z) step := by
  have hQ0 : ∀ k : ℕ, PowerSeries.coeff 0 (z * qX ^ (step * k)) = 0 := by
    intro k
    rw [PowerSeries.coeff_mul]
    simp [hz]
  let S : ℕ → PS := fun k =>
    infSum (fun n => qPoch a step n * invQPochMon 1 step step n * (z * qX ^ (step * k)) ^ n)
  let G : ℕ → PS := fun k => qPochInf (z * qX ^ (step * k)) step * S k
  have hS_stable : ∀ k, SumStable
      (fun n => qPoch a step n * invQPochMon 1 step step n * (z * qX ^ (step * k)) ^ n) := by
    intro k n d hdn
    rcases n with _ | n
    · omega
    · exact coeff_mul_zero_of_right (N := d)
        (fun t ht => coeff_pow_zero_of_coeff_zero (hQ0 k) (n + 1) t (by omega)) d le_rfl
  have hS_rec : ∀ k,
      (1 - z * qX ^ (step * k)) * S k =
        (1 - a * (z * qX ^ (step * k))) * S (k + 1) := by
    intro k
    set w : PS := z * qX ^ (step * k)
    have hwQ : z * qX ^ (step * (k + 1)) = w * qX ^ step := by
      dsimp only [w]
      have : step * (k + 1) = step * k + step := by ring
      rw [this, pow_add, mul_assoc]
    have hL : (1 - w) * S k =
        1 + infSum (fun n =>
          (qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) -
           qPoch a step n * invQPochMon 1 step step n) * w ^ (n + 1)) := by
      have h1 : (1 - w) * S k = S k - w * S k := by ring
      rw [h1]
      have hSk : S k = 1 + infSum (fun n =>
          qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * w ^ (n + 1)) := by
        dsimp only [S]
        rw [infSum_cons (hS_stable k)]
        simp only [qPoch, invQPochMon, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one]; rfl
      have hwSk : w * S k = infSum (fun n =>
          qPoch a step n * invQPochMon 1 step step n * w ^ (n + 1)) := by
        dsimp only [S]
        rw [infSum_mul_left w (hS_stable k)]
        apply infSum_congr
        intro n; rw [pow_succ]; ring
      rw [hwSk, hSk, add_sub_assoc, ← infSum_sub]
      congr 1
      apply infSum_congr
      intro n; ring
    have hR : (1 - a * w) * S (k + 1) =
        1 + infSum (fun n =>
          (qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) -
           a * qPoch a step n * invQPochMon 1 step step n * qX ^ (step * n)) * w ^ (n + 1)) := by
      have h1 : (1 - a * w) * S (k + 1) = S (k + 1) - (a * w) * S (k + 1) := by ring
      rw [h1]
      have hS1 : S (k + 1) = 1 + infSum (fun n =>
          qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) * w ^ (n + 1)) := by
        dsimp only [S]
        rw [infSum_cons (hS_stable (k + 1))]
        simp only [qPoch, invQPochMon, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one, hwQ]
        congr 1
        apply infSum_congr
        intro n
        rw [mul_pow, ← pow_mul]
        ring
      have hwS1 : (a * w) * S (k + 1) = infSum (fun n =>
          a * qPoch a step n * invQPochMon 1 step step n * qX ^ (step * n) * w ^ (n + 1)) := by
        dsimp only [S]
        rw [infSum_mul_left (a * w) (hS_stable (k + 1))]
        apply infSum_congr
        intro n
        rw [hwQ, mul_pow, ← pow_mul, pow_succ]
        ring
      rw [hwS1, hS1, add_sub_assoc, ← infSum_sub]
      congr 1
      apply infSum_congr
      intro n; ring
    rw [hL, hR]
    congr 1
    apply infSum_congr
    intro n
    congr 1
    have hfactor : qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) *
        (1 - qX ^ (step * (n + 1))) =
        qPoch a step n * invQPochMon 1 step step n * (1 - a * qX ^ (step * n)) := by
      have hp1 : qPoch a step (n + 1) = qPoch a step n * (1 - a * qX ^ (step * n)) := by
        simp [qPoch, Finset.prod_range_succ]
      have hi1 : invQPochMon 1 step step (n + 1) =
          invQPochMon 1 step step n * geom 1 (step + step * n) := by
        simp [invQPochMon, Finset.prod_range_succ]
      have hgeom : geom 1 (step + step * n) * (1 - qX ^ (step * (n + 1))) = 1 := by
        have hstep_eq : step * (n + 1) = step + step * n := by ring
        rw [hstep_eq]
        simpa using geom_mul_one_sub 1 (step + step * n) (by omega)
      rw [hp1, hi1]
      calc
        qPoch a step n * (1 - a * qX ^ (step * n)) *
            (invQPochMon 1 step step n * geom 1 (step + step * n)) *
            (1 - qX ^ (step * (n + 1)))
            = qPoch a step n * invQPochMon 1 step step n * (1 - a * qX ^ (step * n)) *
              (geom 1 (step + step * n) * (1 - qX ^ (step * (n + 1)))) := by ring
        _ = qPoch a step n * invQPochMon 1 step step n * (1 - a * qX ^ (step * n)) := by
            rw [hgeom, mul_one]
    have hsub : qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) -
        qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) =
        qPoch a step n * invQPochMon 1 step step n -
        a * qPoch a step n * invQPochMon 1 step step n * qX ^ (step * n) := by
      have h1 : qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) *
          (1 - qX ^ (step * (n + 1))) =
          qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) -
          qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) := by ring
      have h2 : qPoch a step n * invQPochMon 1 step step n * (1 - a * qX ^ (step * n)) =
          qPoch a step n * invQPochMon 1 step step n -
          a * qPoch a step n * invQPochMon 1 step step n * qX ^ (step * n) := by ring
      rw [← h1, ← h2, hfactor]
    have hadd := congrArg (fun t => t + qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) - qPoch a step n * invQPochMon 1 step step n) hsub
    have hL' : qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) -
        qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) +
        qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) -
        qPoch a step n * invQPochMon 1 step step n =
        qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) -
        qPoch a step n * invQPochMon 1 step step n := by ring
    have hR' : qPoch a step n * invQPochMon 1 step step n -
        a * qPoch a step n * invQPochMon 1 step step n * qX ^ (step * n) +
        qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) -
        qPoch a step n * invQPochMon 1 step step n =
        qPoch a step (n + 1) * invQPochMon 1 step step (n + 1) * qX ^ (step * (n + 1)) -
        a * qPoch a step n * invQPochMon 1 step step n * qX ^ (step * n) := by ring
    rw [hL', hR'] at hadd
    exact hadd
  have hG_rec : ∀ k, G k = (1 - (a * z) * qX ^ (step * k)) * G (k + 1) := by
    intro k
    dsimp only [G]
    rw [qPochInf_cons (hQ0 k) hstep]
    have hwQ : z * qX ^ (step * k) * qX ^ step = z * qX ^ (step * (k + 1)) := by
      have : step * (k + 1) = step * k + step := by ring
      rw [this, pow_add, mul_assoc]
    rw [hwQ]
    calc
      (1 - z * qX ^ (step * k)) * qPochInf (z * qX ^ (step * (k + 1))) step * S k
          = qPochInf (z * qX ^ (step * (k + 1))) step * ((1 - z * qX ^ (step * k)) * S k) := by ring
      _ = qPochInf (z * qX ^ (step * (k + 1))) step *
            ((1 - a * (z * qX ^ (step * k))) * S (k + 1)) := by rw [hS_rec k]
      _ = (1 - (a * z) * qX ^ (step * k)) *
            (qPochInf (z * qX ^ (step * (k + 1))) step * S (k + 1)) := by ring
  have hG_iter : ∀ M, G 0 = qPoch (a * z) step M * G M := by
    intro M
    induction M with
    | zero => simp [qPoch]
    | succ M ih =>
      rw [ih, hG_rec M]
      simp only [qPoch, Finset.prod_range_succ]
      ring
  have hG_one : ∀ N, EqMod N (G (N + 1)) 1 := by
    intro N
    dsimp only [G]
    have hP1 : EqMod N (qPochInf (z * qX ^ (step * (N + 1))) step) 1 := by
      have h1 := infProd_eqMod_prod_range (prodStable_qPoch (hQ0 (N + 1)) hstep) (N := N) (M := N) le_rfl
      refine eqMod_trans h1 ?_
      have hall : ∀ j ∈ Finset.range N, EqMod N (1 - z * qX ^ (step * (N + 1)) * qX ^ (step * j)) 1 := by
        intro j _
        rw [mul_assoc, ← pow_add]
        exact eqMod_mono (by nlinarith) (eqMod_one_sub_a_X_pow hz (step * (N + 1) + step * j))
      simpa using eqMod_prod (Finset.range N) _ (fun _ => (1 : PS)) hall
    have hS1 : EqMod N (S (N + 1)) 1 := by
      dsimp only [S]
      have hcons := infSum_cons (hS_stable (N + 1))
      have hz0 : qPoch a step 0 * invQPochMon 1 step step 0 * (z * qX ^ (step * (N + 1))) ^ 0 = 1 := by simp [qPoch, invQPochMon]
      rw [hcons, hz0]
      intro d hd
      rw [map_add]
      have htail : PowerSeries.coeff d (infSum (fun j =>
          qPoch a step (j + 1) * invQPochMon 1 step step (j + 1) *
          (z * qX ^ (step * (N + 1))) ^ (j + 1))) = 0 := by
        simp only [infSum, PowerSeries.coeff_mk]
        apply Finset.sum_eq_zero
        intro j _
        rw [pow_succ, mul_pow, ← pow_mul]
        have hdeg : d < step * (N + 1) := by nlinarith
        have hrew : qPoch a step (j + 1) * invQPochMon 1 step step (j + 1) *
            (z ^ j * qX ^ (step * (N + 1) * j) * (z * qX ^ (step * (N + 1)))) =
            qPoch a step (j + 1) * invQPochMon 1 step step (j + 1) *
            (z ^ j * qX ^ (step * (N + 1) * j)) * z * qX ^ (step * (N + 1)) := by ring
        rw [hrew]
        exact coeff_mul_X_pow_zero _ hdeg
      rw [htail, add_zero]
    simpa only [mul_one] using eqMod_mul hP1 hS1
  have hG0 : G 0 = qPochInf z step *
      infSum (fun n => qPoch a step n * invQPochMon 1 step step n * z ^ n) := by
    simp [G, S]
  rw [← hG0]
  apply eq_of_eqMod
  intro N
  rw [hG_iter (N + 1)]
  have h1 := eqMod_mul (eqMod_refl N (qPoch (a * z) step (N + 1))) (hG_one N)
  rw [mul_one] at h1
  have ha00 : PowerSeries.coeff 0 (a * z) = 0 := by rw [PowerSeries.coeff_mul]; simp [hz]
  have h2 := infProd_eqMod_prod_range (prodStable_qPoch ha00 hstep) (N := N) (M := N + 1) (by omega)
  exact eqMod_trans h1 (eqMod_symm h2)

/-- Monomial `q`-Gauss summation in `PowerSeries ℤ` with `a = X^ca`, `b = X^cb`, `z = X^cz`, `c = a * b * z`. -/
theorem q_gauss_monomial {ca cb cz step : ℕ} (hca : 1 ≤ ca) (hcb : 1 ≤ cb) (hcz : 1 ≤ cz)
    (hstep : 1 ≤ step) :
    qPochInf (qX ^ (ca + cb + cz)) step * qPochInf (qX ^ cz) step *
      infSum (fun n =>
        qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
        invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
        (qX ^ cz) ^ n) =
      qPochInf (qX ^ (ca + cz)) step * qPochInf (qX ^ (cb + cz)) step := by
  have hX0 : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff 0 (qX ^ m) = 0 := by
    intro m hm
    simp [qX, PowerSeries.coeff_X_pow, show (0 : ℕ) ≠ m by omega]
  have hca0 := hX0 ca hca
  have hcb0 := hX0 cb hcb
  have hcz0 := hX0 cz hcz
  have hc0 := hX0 (ca + cb + cz) (by omega)
  have hac0 := hX0 (ca + cz) (by omega)
  have hbc0 := hX0 (cb + cz) (by omega)
  have hpow_add : ∀ r s : ℕ, qX ^ r * qX ^ s = qX ^ (r + s) := fun r s => (pow_add qX r s).symm
  -- Step 1: Simplify each summand times `qPochInf (qX^(ca+cb+cz))` via `qPochInf_split` + Cauchy!
  have hsum_stable_n : SumStable (fun n =>
      qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
      invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
      (qX ^ cz) ^ n) := by
    intro n d hdn
    rcases n with _ | n
    · omega
    · exact coeff_mul_zero_of_right (N := d)
        (fun t ht => coeff_pow_zero_of_coeff_zero hcz0 (n + 1) t (by omega)) d le_rfl
  have hterm : ∀ n,
      qPochInf (qX ^ (ca + cb + cz)) step *
        (qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
          invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
          (qX ^ cz) ^ n) =
      qPochInf (qX ^ cb) step *
        infSum (fun j =>
          qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
          (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n)) := by
    intro n
    have hsplit_c : qPochInf (qX ^ (ca + cb + cz)) step * invQPochMon 1 (ca + cb + cz) step n =
        qPochInf (qX ^ (ca + cb + cz) * qX ^ (step * n)) step := by
      rw [qPochInf_split hc0 hstep n]
      have hinv : qPoch (qX ^ (ca + cb + cz)) step n * invQPochMon 1 (ca + cb + cz) step n = 1 := by
        simpa using qPoch_mul_invQPochMon 1 (ca + cb + cz) step n (by omega)
      calc
        qPoch (qX ^ (ca + cb + cz)) step n *
            qPochInf (qX ^ (ca + cb + cz) * qX ^ (step * n)) step *
            invQPochMon 1 (ca + cb + cz) step n
            = (qPoch (qX ^ (ca + cb + cz)) step n * invQPochMon 1 (ca + cb + cz) step n) *
              qPochInf (qX ^ (ca + cb + cz) * qX ^ (step * n)) step := by ring
        _ = qPochInf (qX ^ (ca + cb + cz) * qX ^ (step * n)) step := by rw [hinv, one_mul]
    have hbn0 : PowerSeries.coeff 0 (qX ^ (cb + step * n)) = 0 := hX0 _ (by omega)
    have hcauchy_n := cauchy_qbinomial (qX ^ (ca + cz)) (qX ^ (cb + step * n)) hbn0 hstep
    have harg : qX ^ (ca + cz) * qX ^ (cb + step * n) =
        qX ^ (ca + cb + cz) * qX ^ (step * n) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [harg] at hcauchy_n
    -- Multiply both sides of target by `qPochInf (qX^(cb + step * n))` (unit!) to cancel!
    apply mul_left_cancel_unit (coeff_zero_qPochInf hbn0 hstep)
    have hsplit_b : qPochInf (qX ^ cb) step =
        qPoch (qX ^ cb) step n * qPochInf (qX ^ (cb + step * n)) step := by
      rw [qPochInf_split hcb0 hstep n, ← pow_add]
    have hjs_stable : SumStable (fun j =>
        qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ (cb + step * n)) ^ j) := by
      intro j d hdj
      rcases j with _ | j
      · omega
      · exact coeff_mul_zero_of_right (N := d)
          (fun t ht => coeff_pow_zero_of_coeff_zero hbn0 (j + 1) t (by omega)) d le_rfl
    have hRHS_rew :
        infSum (fun j =>
          qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
          (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n)) =
        (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ cz) ^ n) *
          infSum (fun j =>
            qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j *
            (qX ^ (cb + step * n)) ^ j) := by
      rw [infSum_mul_left _ hjs_stable]
      apply infSum_congr
      intro j
      have hexp1 : (qX ^ (cz + step * j)) ^ n = (qX ^ cz) ^ n * qX ^ (step * j * n) := by
        rw [pow_add, mul_pow]; rw [← pow_mul qX (step * j) n]
      have hexp2 : (qX ^ (cb + step * n)) ^ j = (qX ^ cb) ^ j * qX ^ (step * j * n) := by
        rw [pow_add, mul_pow]; rw [← pow_mul qX (step * n) j]
        congr 2; ring
      rw [hexp1, hexp2]
      ring
    rw [hRHS_rew]
    calc
      qPochInf (qX ^ (cb + step * n)) step *
          (qPochInf (qX ^ (ca + cb + cz)) step *
            (qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
              invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
              (qX ^ cz) ^ n))
          = (qPoch (qX ^ cb) step n * qPochInf (qX ^ (cb + step * n)) step) *
            (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ cz) ^ n) *
            (qPochInf (qX ^ (ca + cb + cz)) step * invQPochMon 1 (ca + cb + cz) step n) := by ring
      _ = qPochInf (qX ^ cb) step *
            (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ cz) ^ n) *
            qPochInf (qX ^ (ca + cb + cz) * qX ^ (step * n)) step := by
            rw [← hsplit_b, hsplit_c]
      _ = qPochInf (qX ^ cb) step *
            (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ cz) ^ n) *
            (qPochInf (qX ^ (cb + step * n)) step *
              infSum (fun j =>
                qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j *
                (qX ^ (cb + step * n)) ^ j)) := by rw [← hcauchy_n]
      _ = qPochInf (qX ^ (cb + step * n)) step *
            (qPochInf (qX ^ cb) step *
              ((qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ cz) ^ n) *
                infSum (fun j =>
                  qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j *
                  (qX ^ (cb + step * n)) ^ j))) := by ring
  -- Step 2: Pull `qPochInf (qX^(ca+cb+cz))` inside `infSum`, apply `hterm`, swap sums!
  rw [mul_assoc, infSum_mul_left _ hsum_stable_n]
  rw [infSum_mul_left _ (sumStable_mul_left _ hsum_stable_n)]
  have hrew2 : infSum (fun n =>
      qPochInf (qX ^ (ca + cb + cz)) step *
        (qPochInf (qX ^ cz) step *
          (qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
            invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
            (qX ^ cz) ^ n))) =
      qPochInf (qX ^ cz) step * qPochInf (qX ^ cb) step *
        infSum (fun n => infSum (fun j =>
          qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
          (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n))) := by
    have hst : SumStable (fun n => infSum (fun j =>
        qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
        (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n))) := by
      intro n d hdn
      simp only [infSum, PowerSeries.coeff_mk]
      apply Finset.sum_eq_zero
      intro j _
      rcases n with _ | n
      · omega
      · have hzj0 : PowerSeries.coeff 0 (qX ^ (cz + step * j)) = 0 := hX0 _ (by omega)
        have hzpow : ∀ t ≤ d, PowerSeries.coeff t
            (qPoch (qX ^ ca) step (n + 1) * invQPochMon 1 step step (n + 1) *
            (qX ^ (cz + step * j)) ^ (n + 1)) = 0 :=
          coeff_mul_zero_of_right (fun t ht => coeff_pow_zero_of_coeff_zero hzj0 (n + 1) t (by omega))
        exact coeff_mul_zero_of_right hzpow d le_rfl
    rw [infSum_mul_left _ hst]
    apply infSum_congr
    intro n
    calc
      qPochInf (qX ^ (ca + cb + cz)) step *
          (qPochInf (qX ^ cz) step *
            (qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
              invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
              (qX ^ cz) ^ n))
          = qPochInf (qX ^ cz) step *
            (qPochInf (qX ^ (ca + cb + cz)) step *
              (qPoch (qX ^ ca) step n * qPoch (qX ^ cb) step n *
                invQPochMon 1 step step n * invQPochMon 1 (ca + cb + cz) step n *
                (qX ^ cz) ^ n)) := by ring
      _ = qPochInf (qX ^ cz) step * qPochInf (qX ^ cb) step *
            infSum (fun j =>
              qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
              (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n)) := by
            rw [hterm n]; ring
  rw [hrew2, infSum_swap]
  -- Step 3: Collapse inner n-sum via `cauchy_qbinomial (qX^ca) (qX^(cz + step * j))`!
  have hst_j : SumStable (fun j => infSum (fun n =>
      qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
      (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n))) := by
    intro j d hdj
    simp only [infSum, PowerSeries.coeff_mk]
    apply Finset.sum_eq_zero
    intro n _
    rcases j with _ | j
    · omega
    · have hleft : ∀ t ≤ d, PowerSeries.coeff t
          (qPoch (qX ^ (ca + cz)) step (j + 1) * invQPochMon 1 step step (j + 1) *
          (qX ^ cb) ^ (j + 1)) = 0 :=
        coeff_mul_zero_of_right (fun t ht => coeff_pow_zero_of_coeff_zero hcb0 (j + 1) t (by omega))
      exact coeff_mul_zero_of_left hleft d le_rfl
  have hinner : ∀ j,
      qPochInf (qX ^ cz) step *
        infSum (fun n =>
          qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
          (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n)) =
      qPochInf (qX ^ (ca + cz)) step *
        (qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j) := by
    intro j
    have hzj0 : PowerSeries.coeff 0 (qX ^ (cz + step * j)) = 0 := hX0 _ (by omega)
    have hsn : SumStable (fun n =>
        qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n) := by
      intro n d hdn
      rcases n with _ | n
      · omega
      · exact coeff_mul_zero_of_right (N := d)
          (fun t ht => coeff_pow_zero_of_coeff_zero hzj0 (n + 1) t (by omega)) d le_rfl
    rw [← infSum_mul_left _ hsn]
    have hsplit_z : qPochInf (qX ^ cz) step =
        qPoch (qX ^ cz) step j * qPochInf (qX ^ (cz + step * j)) step := by
      rw [qPochInf_split hcz0 hstep j, ← pow_add]
    have hsplit_ac : qPochInf (qX ^ (ca + cz)) step =
        qPoch (qX ^ (ca + cz)) step j * qPochInf (qX ^ ca * qX ^ (cz + step * j)) step := by
      rw [qPochInf_split hac0 hstep j]
      congr 2
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hcauchy_j := cauchy_qbinomial (qX ^ ca) (qX ^ (cz + step * j)) hzj0 hstep
    calc
      qPochInf (qX ^ cz) step *
          (qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
            infSum (fun n =>
              qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n))
          = (qPoch (qX ^ (ca + cz)) step j *
              (qPochInf (qX ^ (cz + step * j)) step *
                infSum (fun n =>
                  qPoch (qX ^ ca) step n * invQPochMon 1 step step n *
                  (qX ^ (cz + step * j)) ^ n))) *
            (qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j) := by
            rw [hsplit_z]; ring
      _ = (qPoch (qX ^ (ca + cz)) step j * qPochInf (qX ^ ca * qX ^ (cz + step * j)) step) *
            (qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j) := by
            rw [hcauchy_j]
      _ = qPochInf (qX ^ (ca + cz)) step *
            (qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j) := by
            rw [← hsplit_ac]
  -- Step 4: Final Cauchy call on the outer `j`-sum!
  have hst_final : SumStable (fun j =>
      qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j) := by
    intro j d hdj
    rcases j with _ | j
    · omega
    · exact coeff_mul_zero_of_right (N := d)
        (fun t ht => coeff_pow_zero_of_coeff_zero hcb0 (j + 1) t (by omega)) d le_rfl
  calc
    qPochInf (qX ^ cz) step * qPochInf (qX ^ cb) step *
        infSum (fun j => infSum (fun n =>
          qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
          (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n)))
        = qPochInf (qX ^ cb) step *
          (qPochInf (qX ^ cz) step *
            infSum (fun j => infSum (fun n =>
              qPoch (qX ^ (ca + cz)) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j *
              (qPoch (qX ^ ca) step n * invQPochMon 1 step step n * (qX ^ (cz + step * j)) ^ n)))) := by ring
    _ = qPochInf (qX ^ cb) step *
          infSum (fun j =>
            qPochInf (qX ^ (ca + cz)) step *
              (qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j)) := by
          rw [infSum_mul_left _ hst_j]
          congr 1
          exact infSum_congr hinner
    _ = qPochInf (qX ^ (ca + cz)) step *
          (qPochInf (qX ^ cb) step *
            infSum (fun j =>
              qPoch (qX ^ cz) step j * invQPochMon 1 step step j * (qX ^ cb) ^ j)) := by
          rw [← infSum_mul_left _ hst_final]; ring
    _ = qPochInf (qX ^ (ca + cz)) step * qPochInf (qX ^ cz * qX ^ cb) step := by
          rw [cauchy_qbinomial (qX ^ cz) (qX ^ cb) hcb0 hstep]
    _ = qPochInf (qX ^ (ca + cz)) step * qPochInf (qX ^ (cb + cz)) step := by
          rw [← pow_add, add_comm cz cb]

end Tripod
