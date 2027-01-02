import Tripod.BaileyDecomp

open scoped BigOperators

namespace Tripod

/-- Doubly-differenced distinct-part series `M(q) = (1 - q^2)^2 * (-q^2; q^2)_inf`. -/
noncomputable def M_ser : PS := (1 - qX ^ 2) ^ 2 * D_inf

/-- Finite product `W_prod r = prod_{i = 2}^r (1 + q^{2i})`. -/
noncomputable def W_prod (r : ℕ) : PS :=
  ∏ i ∈ Finset.Icc 2 r, (1 + qX ^ (2 * i))

lemma W_prod_zero : W_prod 0 = 1 := by simp [W_prod]
lemma W_prod_one : W_prod 1 = 1 := by simp [W_prod]

lemma W_prod_succ {r : ℕ} (hr : 1 ≤ r) :
    W_prod (r + 1) = W_prod r * (1 + qX ^ (2 * (r + 1))) := by
  unfold W_prod
  have hmem : r + 1 ∉ Finset.Icc 2 r := by simp
  have hins : insert (r + 1) (Finset.Icc 2 r) = Finset.Icc 2 (r + 1) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← hins, Finset.prod_insert hmem, mul_comm]

/-- Expansion of `W_prod r` as a sum over subsets of `{2, ..., r}`. -/
lemma W_prod_eq_sum_powerset (r : ℕ) :
    W_prod r = ∑ S ∈ (Finset.Icc 2 r).powerset, qX ^ (2 * ∑ i ∈ S, i) := by
  unfold W_prod
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

lemma coeff_W_prod_nonneg (r d : ℕ) : 0 ≤ PowerSeries.coeff d (W_prod r) := by
  rw [W_prod_eq_sum_powerset, map_sum]
  apply Finset.sum_nonneg
  intro S _
  simp only [qX, PowerSeries.coeff_X_pow]
  split_ifs <;> omega

lemma coeff_W_prod_even (r v : ℕ) :
    PowerSeries.coeff (2 * v) (W_prod r) =
      (((Finset.Icc 2 r).powerset.filter (fun S => (∑ i ∈ S, i) = v)).card : ℤ) := by
  rw [W_prod_eq_sum_powerset, map_sum]
  have hpt : ∀ S ∈ (Finset.Icc 2 r).powerset,
      PowerSeries.coeff (2 * v) (qX ^ (2 * ∑ i ∈ S, i)) =
        if (∑ i ∈ S, i) = v then (1 : ℤ) else 0 := by
    intro S _
    simp only [qX, PowerSeries.coeff_X_pow]
    by_cases h : (∑ i ∈ S, i) = v
    · have h2 : 2 * v = 2 * ∑ i ∈ S, i := by omega
      simp only [h, h2, ↓reduceIte]
    · have h2 : ¬ (2 * v = 2 * ∑ i ∈ S, i) := by omega
      simp only [h, h2, ↓reduceIte]
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact twice-telescoped identity for `M_ser = (1 - q^2)^2 * D_inf`:
`M_ser = 1 - q^2 + q^6 - q^8 + q^10 + sum_{j >= 0} q^{6(j+3)} * W_prod (j + 1)`. -/
theorem M_ser_expansion :
    M_ser =
      (1 - qX ^ 2 + qX ^ 6 - qX ^ 8 + qX ^ 10) +
      infSum (fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1)) := by
  let v : ℕ → PS := fun m => qPoch (-(qX ^ 2)) 2 m
  have hv_succ : ∀ m : ℕ, v (m + 1) - v m = qX ^ (2 * (m + 1)) * v m := by
    intro m
    dsimp only [v]
    unfold qPoch
    rw [Finset.prod_range_succ]
    have hexp : -(qX ^ 2) * qX ^ (2 * m) = -(qX ^ (2 * (m + 1))) := by
      rw [neg_mul, ← pow_add]; congr 2; ring
    rw [hexp, sub_neg_eq_add]; ring
  have hD_exp : D_inf = 1 + infSum (fun m => qX ^ (2 * (m + 1)) * v m) := by
    have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have hn2 : PowerSeries.coeff 0 (-(qX ^ 2)) = 0 := by rw [map_neg, h2, neg_zero]
    have hv_lim : ∀ m : ℕ, EqMod m (v m) D_inf := fun m =>
      eqMod_symm (infProd_eqMod_prod_range (prodStable_qPoch hn2 (by omega : 1 ≤ 2))
        (N := m) (M := m) le_rfl)
    have htel := infSum_telescope hv_lim
    have hneg : infSum (fun m => v (m + 1) - v m) = D_inf - v 0 := by
      have h1 : infSum (fun m => v (m + 1) - v m) = - infSum (fun m => v m - v (m + 1)) := by
        apply PowerSeries.ext; intro d
        unfold infSum
        rw [map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro m _
        rw [← map_neg, neg_sub]
      rw [h1, htel, neg_sub]
    have hv0 : v 0 = 1 := by simp [v, qPoch]
    rw [hv0] at hneg
    have heq : infSum (fun m => qX ^ (2 * (m + 1)) * v m) = D_inf - 1 := by
      rw [← hneg]
      exact infSum_congr (fun m => (hv_succ m).symm)
    calc
      D_inf = 1 + (D_inf - 1) := by ring
      _ = 1 + infSum (fun m => qX ^ (2 * (m + 1)) * v m) := by rw [heq]
  -- First difference: `(1 - q^2) * D_inf = 1 + sum_{j >= 0} q^{4j+6} * v j`
  have h1diff : (1 - qX ^ 2) * D_inf = 1 + infSum (fun j => qX ^ (4 * j + 6) * v j) := by
    have hst : SumStable (fun m => qX ^ (2 * (m + 1)) * v m) := by
      intro m d hdm; dsimp only
      exact coeff_X_pow_mul_zero _ (by omega)
    rw [hD_exp, mul_add, mul_one, infSum_mul_left _ hst]
    have hsub : infSum (fun m => (1 - qX ^ 2) * (qX ^ (2 * (m + 1)) * v m)) =
        infSum (fun m => qX ^ (2 * (m + 1)) * v m) -
        infSum (fun m => qX ^ (2 * (m + 2)) * v m) := by
      rw [← infSum_sub]
      apply infSum_congr; intro m
      have hp : qX ^ 2 * qX ^ (2 * (m + 1)) = qX ^ (2 * (m + 2)) := by
        rw [← pow_add]; congr 1; ring
      calc
        (1 - qX ^ 2) * (qX ^ (2 * (m + 1)) * v m)
            = qX ^ (2 * (m + 1)) * v m - (qX ^ 2 * qX ^ (2 * (m + 1))) * v m := by ring
        _ = qX ^ (2 * (m + 1)) * v m - qX ^ (2 * (m + 2)) * v m := by rw [hp]
    rw [hsub, infSum_cons hst]
    have hv0 : v 0 = 1 := by simp [v, qPoch]
    have hterm0 : qX ^ (2 * (0 + 1)) * v 0 = qX ^ 2 := by rw [hv0]; simp
    rw [hterm0, add_sub_assoc, ← infSum_sub]
    have hcomb : infSum (fun m => qX ^ (2 * (m + 1 + 1)) * v (m + 1) - qX ^ (2 * (m + 2)) * v m) =
        infSum (fun j => qX ^ (4 * j + 6) * v j) := by
      apply infSum_congr; intro j
      have hidx : 2 * (j + 1 + 1) = 2 * (j + 2) := by ring
      rw [hidx]
      calc
        qX ^ (2 * (j + 2)) * v (j + 1) - qX ^ (2 * (j + 2)) * v j
            = qX ^ (2 * (j + 2)) * (v (j + 1) - v j) := by ring
        _ = qX ^ (2 * (j + 2)) * (qX ^ (2 * (j + 1)) * v j) := by rw [hv_succ]
        _ = (qX ^ (2 * (j + 2)) * qX ^ (2 * (j + 1))) * v j := by ring
        _ = qX ^ (4 * j + 6) * v j := by rw [← pow_add]; congr 2; ring
    rw [hcomb]; ring
  -- Relate `v (r + 1) = (1 + q^2) * W_prod (r + 1)`
  have hv_W : ∀ r : ℕ, v (r + 1) = (1 + qX ^ 2) * W_prod (r + 1) := by
    intro r
    induction r with
    | zero =>
      simp [v, qPoch, W_prod]
    | succ r ih =>
      have hv_step : v (r + 2) = v (r + 1) * (1 + qX ^ (2 * (r + 2))) := by
        dsimp only [v]; unfold qPoch
        rw [Finset.prod_range_succ]
        have he : -(qX ^ 2) * qX ^ (2 * (r + 1)) = -(qX ^ (2 * (r + 2))) := by
          rw [neg_mul, ← pow_add]; congr 2; ring
        rw [he, sub_neg_eq_add]
      rw [hv_step, ih, W_prod_succ (by omega : 1 ≤ r + 1)]; ring
  -- Second difference!
  have hst1 : SumStable (fun j => qX ^ (4 * j + 6) * v j) := by
    intro j d hdj; dsimp only
    exact coeff_X_pow_mul_zero _ (by omega)
  have hstW : SumStable (fun r => qX ^ (4 * r + 10) * W_prod (r + 1)) := by
    intro r d hdr; dsimp only
    exact coeff_X_pow_mul_zero _ (by omega)
  unfold M_ser
  rw [sq, mul_assoc, h1diff, infSum_cons hst1]
  have hv0 : v 0 = 1 := by simp [v, qPoch]
  have h0term : qX ^ (4 * 0 + 6) * v 0 = qX ^ 6 := by rw [hv0]; simp
  rw [h0term, mul_add, mul_add]
  have htail_rew : (1 - qX ^ 2) * infSum (fun j => qX ^ (4 * (j + 1) + 6) * v (j + 1)) =
      (1 - qX ^ 4) * infSum (fun r => qX ^ (4 * r + 10) * W_prod (r + 1)) := by
    rw [infSum_mul_left _ (sumStable_shift hst1), infSum_mul_left _ hstW]
    apply infSum_congr; intro r
    rw [hv_W r]
    have h4 : (1 - qX ^ 2) * (1 + qX ^ 2) = 1 - qX ^ 4 := by
      have : qX ^ 2 * qX ^ 2 = qX ^ 4 := by rw [← pow_add]
      calc
        (1 - qX ^ 2) * (1 + qX ^ 2) = 1 - qX ^ 2 * qX ^ 2 := by ring
        _ = 1 - qX ^ 4 := by rw [this]
    have hi : 4 * (r + 1) + 6 = 4 * r + 10 := by ring
    rw [hi, ← h4]; ring
  rw [htail_rew, infSum_mul_left _ hstW]
  have hsub2 : infSum (fun r => (1 - qX ^ 4) * (qX ^ (4 * r + 10) * W_prod (r + 1))) =
      infSum (fun r => qX ^ (4 * r + 10) * W_prod (r + 1)) -
      infSum (fun r => qX ^ (4 * r + 14) * W_prod (r + 1)) := by
    rw [← infSum_sub]
    apply infSum_congr; intro r
    have hp : qX ^ 4 * qX ^ (4 * r + 10) = qX ^ (4 * r + 14) := by
      rw [← pow_add]; congr 1; ring
    calc
      (1 - qX ^ 4) * (qX ^ (4 * r + 10) * W_prod (r + 1))
          = qX ^ (4 * r + 10) * W_prod (r + 1) - (qX ^ 4 * qX ^ (4 * r + 10)) * W_prod (r + 1) := by ring
      _ = qX ^ (4 * r + 10) * W_prod (r + 1) - qX ^ (4 * r + 14) * W_prod (r + 1) := by rw [hp]
  rw [hsub2, infSum_cons hstW]
  have hW0 : qX ^ (4 * 0 + 10) * W_prod (0 + 1) = qX ^ 10 := by
    simp [W_prod_one]
  rw [hW0, add_sub_assoc, ← infSum_sub]
  have hcomb2 : infSum (fun r =>
      qX ^ (4 * (r + 1) + 10) * W_prod (r + 1 + 1) - qX ^ (4 * r + 14) * W_prod (r + 1)) =
      infSum (fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1)) := by
    apply infSum_congr; intro j
    have hi : 4 * (j + 1) + 10 = 4 * j + 14 := by ring
    rw [hi, W_prod_succ (by omega : 1 ≤ j + 1)]
    have hp : qX ^ (4 * j + 14) * qX ^ (2 * (j + 1 + 1)) = qX ^ (6 * (j + 3)) := by
      rw [← pow_add]; congr 1; ring
    calc
      qX ^ (4 * j + 14) * (W_prod (j + 1) * (1 + qX ^ (2 * (j + 1 + 1)))) -
          qX ^ (4 * j + 14) * W_prod (j + 1)
          = (qX ^ (4 * j + 14) * qX ^ (2 * (j + 1 + 1))) * W_prod (j + 1) := by ring
      _ = qX ^ (6 * (j + 3)) * W_prod (j + 1) := by rw [hp]
  have hq8 : qX ^ 2 * qX ^ 6 = qX ^ 8 := by rw [← pow_add]
  rw [hcomb2]
  calc
    (1 - qX ^ 2) * 1 + ((1 - qX ^ 2) * qX ^ 6 +
        (qX ^ 10 + infSum fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1)))
        = 1 - qX ^ 2 + qX ^ 6 - qX ^ 2 * qX ^ 6 + qX ^ 10 +
          infSum fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1) := by ring
    _ = 1 - qX ^ 2 + qX ^ 6 - qX ^ 8 + qX ^ 10 +
          infSum fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1) := by rw [hq8]

/-- Coefficients of `M_ser` are nonnegative everywhere except `d = 2` and `d = 8` (both `-1`). -/
lemma coeff_M_ser_eq_neg_one_at_two : PowerSeries.coeff 2 M_ser = -1 := by
  rw [M_ser_expansion, map_add]
  have htail : PowerSeries.coeff 2 (infSum (fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1))) = 0 := by
    unfold infSum; rw [PowerSeries.coeff_mk]
    apply Finset.sum_eq_zero; intro j _
    exact coeff_X_pow_mul_zero _ (by omega)
  rw [htail, add_zero]
  simp [qX, PowerSeries.coeff_X_pow]

lemma coeff_M_ser_eq_neg_one_at_eight : PowerSeries.coeff 8 M_ser = -1 := by
  rw [M_ser_expansion, map_add]
  have htail : PowerSeries.coeff 8 (infSum (fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1))) = 0 := by
    unfold infSum; rw [PowerSeries.coeff_mk]
    apply Finset.sum_eq_zero; intro j _
    exact coeff_X_pow_mul_zero _ (by omega)
  rw [htail, add_zero]
  simp [qX, PowerSeries.coeff_X_pow]

lemma coeff_M_ser_nonneg_of_ne {d : ℕ} (h2 : d ≠ 2) (h8 : d ≠ 8) :
    0 ≤ PowerSeries.coeff d M_ser := by
  rw [M_ser_expansion, map_add]
  have hpoly : 0 ≤ PowerSeries.coeff d (1 - qX ^ 2 + qX ^ 6 - qX ^ 8 + qX ^ 10) := by
    simp only [map_add, map_sub, PowerSeries.coeff_one, qX, PowerSeries.coeff_X_pow, h2, h8,
      ↓reduceIte]
    split_ifs <;> omega
  have htail : 0 ≤ PowerSeries.coeff d (infSum (fun j => qX ^ (6 * (j + 3)) * W_prod (j + 1))) := by
    unfold infSum; rw [PowerSeries.coeff_mk]
    apply Finset.sum_nonneg; intro j _
    by_cases hle : 6 * (j + 3) ≤ d
    · have hdeq : d = (d - 6 * (j + 3)) + 6 * (j + 3) := by omega
      dsimp only
      conv_rhs => rw [hdeq]
      rw [show qX ^ (6 * (j + 3)) = PowerSeries.X ^ (6 * (j + 3)) from rfl,
        PowerSeries.coeff_X_pow_mul]
      exact coeff_W_prod_nonneg _ _
    · rw [coeff_X_pow_mul_zero _ (by omega)]
  linarith

/-- Subset-injection lower bound: for `k >= 2` and `2 * u >= k^2 + 9 * k + 34`,
`2^(k - 1) <= coeff (2 * u) M_ser`. -/
theorem coeff_M_ser_lower {k u : ℕ} (hk : 2 ≤ k) (hu : k ^ 2 + 9 * k + 34 ≤ 2 * u) :
    ((2 : ℤ) ^ (k - 1)) ≤ PowerSeries.coeff (2 * u) M_ser := by
  rw [M_ser_expansion, map_add]
  have hpoly : PowerSeries.coeff (2 * u) (1 - qX ^ 2 + qX ^ 6 - qX ^ 8 + qX ^ 10) = 0 := by
    have hgt : 10 < 2 * u := by nlinarith
    simp only [map_add, map_sub, PowerSeries.coeff_one, qX, PowerSeries.coeff_X_pow]
    have h0 : 2 * u ≠ 0 := by omega
    have h2 : 2 * u ≠ 2 := by omega
    have h6 : 2 * u ≠ 6 := by omega
    have h8 : 2 * u ≠ 8 := by omega
    have h10 : 2 * u ≠ 10 := by omega
    simp only [h0, h2, h6, h8, h10, ↓reduceIte]; ring
  rw [hpoly, zero_add]
  unfold infSum
  rw [PowerSeries.coeff_mk]
  -- Express each summand `j` as the cardinality of subsets `T ⊆ Icc 2 (j + 1)` with `3*(j+3) + sum T = u`
  let fib : ℕ → Finset (Finset ℕ) := fun j =>
    (Finset.Icc 2 (j + 1)).powerset.filter (fun T => 3 * (j + 3) + (∑ i ∈ T, i) = u)
  have hterm : ∀ j ∈ Finset.range (2 * u + 1),
      PowerSeries.coeff (2 * u) (qX ^ (6 * (j + 3)) * W_prod (j + 1)) = ((fib j).card : ℤ) := by
    intro j _
    by_cases hle : 3 * (j + 3) ≤ u
    · have hdeq : 2 * u = 2 * (u - 3 * (j + 3)) + 6 * (j + 3) := by omega
      conv_lhs => rw [hdeq]
      rw [show qX ^ (6 * (j + 3)) = PowerSeries.X ^ (6 * (j + 3)) from rfl,
        PowerSeries.coeff_X_pow_mul, coeff_W_prod_even]
      congr 1; congr 1
      ext T
      simp only [fib, Finset.mem_filter]
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
    · rw [coeff_X_pow_mul_zero _ (by omega)]
      have hempty : fib j = ∅ := by
        ext T; simp only [fib, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, h⟩; omega
      rw [hempty, Finset.card_empty]; rfl
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  have hsum_card : ∑ j ∈ Finset.range (2 * u + 1), (fib j).card =
      ((Finset.range (2 * u + 1)).sigma fib).card := (Finset.card_sigma _ _).symm
  rw [hsum_card]
  -- Define padding injection from `(Finset.Icc 2 k).powerset` into `(Finset.range (2 * u + 1)).sigma fib`
  let padVal : Finset ℕ → ℕ := fun S =>
    let r := (u - ∑ i ∈ S, i) % 3
    if r = 0 then 0
    else if (k + 1) % 3 = r then k + 1
    else if (k + 2) % 3 = r then k + 2
    else k + 3
  let padSet : Finset ℕ → Finset ℕ := fun S =>
    if padVal S = 0 then S else insert (padVal S) S
  let jIdx : Finset ℕ → ℕ := fun S =>
    (u - (∑ i ∈ S, i) - padVal S) / 3 - 3
  have hsum_le : ∀ S ∈ (Finset.Icc 2 k).powerset, 2 * (∑ i ∈ S, i) ≤ k * (k + 1) := by
    intro S hS
    have hsub : S ⊆ Finset.Icc 2 k := Finset.mem_powerset.mp hS
    have hle1 : ∑ i ∈ S, i ≤ ∑ i ∈ Finset.Icc 2 k, i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hle2 : ∑ i ∈ Finset.Icc 2 k, i ≤ ∑ i ∈ Finset.range (k + 1), i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega)
        (fun _ _ _ => Nat.zero_le _)
    have htri : 2 * ∑ i ∈ Finset.range (k + 1), i = k * (k + 1) := by
      have haux : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range (m + 1), i = m * (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]; ring
      exact haux k
    omega
  have hcard_le : ((Finset.Icc 2 k).powerset).card ≤ ((Finset.range (2 * u + 1)).sigma fib).card := by
    apply Finset.card_le_card_of_injOn (fun S => Sigma.mk (jIdx S) (padSet S))
    · intro S hS
      have hSsub : S ⊆ Finset.Icc 2 k := Finset.mem_powerset.mp hS
      have hSle := hsum_le S hS
      have hp_cases : padVal S = 0 ∨ (k + 1 ≤ padVal S ∧ padVal S ≤ k + 3) := by
        dsimp only [padVal]; split_ifs <;> omega
      have hp_mod : padVal S % 3 = (u - ∑ i ∈ S, i) % 3 := by
        dsimp only [padVal]; split_ifs <;> omega
      have hp_le : padVal S ≤ k + 3 := by omega
      have hsum_pad : ∑ i ∈ padSet S, i = (∑ i ∈ S, i) + padVal S := by
        dsimp only [padSet]
        split_ifs with hp0
        · rw [hp0, add_zero]
        · have hnot : padVal S ∉ S := by
            intro hmem
            have := Finset.mem_Icc.mp (hSsub hmem)
            omega
          rw [Finset.sum_insert hnot, add_comm]
      have hrem_ge : 3 * (k + 5) ≤ u - ∑ i ∈ S, i - padVal S := by
        have h2sum : 2 * ((∑ i ∈ S, i) + padVal S) ≤ k ^ 2 + 3 * k + 6 := by nlinarith
        omega
      have hdiv3 : 3 * ((u - ∑ i ∈ S, i - padVal S) / 3) = u - ∑ i ∈ S, i - padVal S := by
        omega
      have hj_ge : k + 2 ≤ jIdx S := by
        dsimp only [jIdx]; omega
      have hj_lt : jIdx S < 2 * u + 1 := by
        dsimp only [jIdx]; omega
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_range.mpr hj_lt, ?_⟩
      simp only [fib, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro x hx
        dsimp only [padSet] at hx
        split_ifs at hx with hp0
        · have := Finset.mem_Icc.mp (hSsub hx)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have := Finset.mem_Icc.mp (hSsub hxS)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [hsum_pad]
        dsimp only [jIdx]
        omega
    · intro S1 hS1 S2 hS2 heq
      have hset : padSet S1 = padSet S2 := by
        have := congrArg Sigma.snd heq
        simpa using this
      have hS1sub : S1 ⊆ Finset.Icc 2 k := Finset.mem_powerset.mp (Finset.mem_coe.mp hS1)
      have hS2sub : S2 ⊆ Finset.Icc 2 k := Finset.mem_powerset.mp (Finset.mem_coe.mp hS2)
      have hrec : ∀ S, S ⊆ Finset.Icc 2 k → padSet S ∩ Finset.Icc 2 k = S := by
        intro S hsub
        have hp_cases : padVal S = 0 ∨ (k + 1 ≤ padVal S ∧ padVal S ≤ k + 3) := by
          dsimp only [padVal]; split_ifs <;> omega
        ext x
        simp only [Finset.mem_inter, Finset.mem_Icc]
        dsimp only [padSet]
        split_ifs with hp0
        · constructor
          · rintro ⟨hx, _⟩; exact hx
          · intro hx; exact ⟨hx, Finset.mem_Icc.mp (hsub hx)⟩
        · simp only [Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hx2, hxk⟩
            · omega
            · exact hx
          · intro hx; exact ⟨Or.inr hx, Finset.mem_Icc.mp (hsub hx)⟩
      rw [← hrec S1 hS1sub, hset, hrec S2 hS2sub]
  have hpow : ((Finset.Icc 2 k).powerset).card = 2 ^ (k - 1) := by
    rw [Finset.card_powerset, Nat.card_Icc]
    have : k + 1 - 2 = k - 1 := by omega
    rw [this]
  rw [hpow] at hcard_le
  exact_mod_cast hcard_le

/-- Pointwise lower bound on `b_ser = M_ser * Psi` from `M_ser`. -/
lemma coeff_b_ser_ge_M_sub_two (n : ℕ) (hn : 10 ≤ n) :
    PowerSeries.coeff (2 * (n / 2)) M_ser - 2 ≤ PowerSeries.coeff n b_ser := by
  have hb_eq : b_ser = M_ser * Psi := by
    unfold b_ser M_ser G_ser; ring
  rw [hb_eq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i M_ser * PowerSeries.coeff j Psi)]
  have hPsi_coeff : ∀ r : ℕ, 0 ≤ PowerSeries.coeff r Psi ∧ PowerSeries.coeff r Psi ≤ 1 := by
    intro r
    unfold Psi infSum
    rw [PowerSeries.coeff_mk]
    have hpt : ∀ k : ℕ, PowerSeries.coeff r (qX ^ (k * (k + 1) / 2)) =
        if r = k * (k + 1) / 2 then (1 : ℤ) else 0 := by
      intro k; simp [qX, PowerSeries.coeff_X_pow]
    rw [Finset.sum_congr rfl (fun k _ => hpt k)]
    have hinj : ∀ k1 k2 : ℕ, k1 * (k1 + 1) / 2 = k2 * (k2 + 1) / 2 → k1 = k2 := by
      intro k1 k2 h
      rcases two_dvd_mul_pred (k1 + 1) with ⟨a, ha⟩
      rcases two_dvd_mul_pred (k2 + 1) with ⟨b, hb⟩
      rw [Nat.add_sub_cancel] at ha hb
      have h1 : k1 * (k1 + 1) / 2 = a := by rw [mul_comm, ha, Nat.mul_div_cancel_left _ (by omega)]
      have h2 : k2 * (k2 + 1) / 2 = b := by rw [mul_comm, hb, Nat.mul_div_cancel_left _ (by omega)]
      have hab : a = b := by omega
      have hmul : (k1 + 1) * k1 = (k2 + 1) * k2 := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    by_cases hex : ∃ k ∈ Finset.range (r + 1), r = k * (k + 1) / 2
    · rcases hex with ⟨k, hk, heq⟩
      rw [Finset.sum_eq_single k]
      · simp only [heq, ↓reduceIte]; omega
      · intro j _ hjk
        have hne : r ≠ j * (j + 1) / 2 := fun h => hjk (hinj j k (h.symm.trans heq))
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd hk h
    · have h0 : ∑ k ∈ Finset.range (r + 1), (if r = k * (k + 1) / 2 then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hne : r ≠ k * (k + 1) / 2 := fun h => hex ⟨k, hk, h⟩
        simp only [hne, ↓reduceIte]
      rw [h0]; omega
  have hPsi0 : PowerSeries.coeff 0 Psi = 1 := by
    unfold Psi infSum; rw [PowerSeries.coeff_mk, Finset.sum_range_one]
    simp [qX]
  have hPsi1 : PowerSeries.coeff 1 Psi = 1 := by
    unfold Psi infSum; rw [PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_range_one]
    simp [qX]
  let d0 : ℕ := 2 * (n / 2)
  have hd0_mem : d0 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have hd0_ne2 : d0 ≠ 2 := by omega
  have hd0_ne8 : d0 ≠ 8 := by omega
  have h2_mem : 2 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have h8_mem : 8 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
  have hterm_d0 : PowerSeries.coeff d0 M_ser * PowerSeries.coeff (n - d0) Psi =
      PowerSeries.coeff d0 M_ser := by
    have hrem : n - d0 = 0 ∨ n - d0 = 1 := by omega
    rcases hrem with h | h <;> rw [h]
    · rw [hPsi0, mul_one]
    · rw [hPsi1, mul_one]
  have hterm_2 : -1 ≤ PowerSeries.coeff 2 M_ser * PowerSeries.coeff (n - 2) Psi := by
    rw [coeff_M_ser_eq_neg_one_at_two]
    have := (hPsi_coeff (n - 2)).2
    linarith
  have hterm_8 : -1 ≤ PowerSeries.coeff 8 M_ser * PowerSeries.coeff (n - 8) Psi := by
    rw [coeff_M_ser_eq_neg_one_at_eight]
    have := (hPsi_coeff (n - 8)).2
    linarith
  let lower : ℕ → ℤ := fun d =>
    if d = d0 then PowerSeries.coeff d0 M_ser
    else if d = 2 then -1
    else if d = 8 then -1
    else 0
  have hpt_le : ∀ d ∈ Finset.range (n + 1),
      lower d ≤ PowerSeries.coeff d M_ser * PowerSeries.coeff (n - d) Psi := by
    intro d _
    dsimp only [lower]
    split_ifs with h1 h2 h3
    · rw [h1, hterm_d0]
    · rw [h2]; exact hterm_2
    · rw [h3]; exact hterm_8
    · exact mul_nonneg (coeff_M_ser_nonneg_of_ne h2 h3) (hPsi_coeff (n - d)).1
  have hsum_lower : ∑ d ∈ Finset.range (n + 1), lower d = PowerSeries.coeff d0 M_ser - 2 := by
    have hsplit : ∑ d ∈ Finset.range (n + 1), lower d =
        ∑ d ∈ Finset.range (n + 1),
          ((if d = d0 then PowerSeries.coeff d0 M_ser else 0) +
           (if d = 2 then (-1 : ℤ) else 0) +
           (if d = 8 then (-1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl; intro d _
      dsimp only [lower]
      by_cases h1 : d = d0
      · subst h1; simp only [hd0_ne2, hd0_ne8, ↓reduceIte]; ring
      · by_cases h2 : d = 2
        · subst h2; simp only [h1, ↓reduceIte, show (2 : ℕ) ≠ 8 by omega]; ring
        · by_cases h3 : d = 8
          · subst h3; simp only [h1, h2, ↓reduceIte]; ring
          · simp only [h1, h2, h3, ↓reduceIte]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hd0_mem, h2_mem, h8_mem, ↓reduceIte]
    ring
  rw [← hsum_lower]
  exact Finset.sum_le_sum hpt_le

/-- All coefficients of `b_ser` for `n >= 70` are nonnegative. -/
lemma coeff_b_ser_nonneg_of_ge_70 {n : ℕ} (hn : 70 ≤ n) :
    0 ≤ PowerSeries.coeff n b_ser := by
  have h1 := coeff_b_ser_ge_M_sub_two n (by omega)
  have h2 := coeff_M_ser_lower (k := 3) (u := n / 2) (by omega) (by omega)
  norm_num at h2
  linarith

/-- Generic `L1 × L∞` convolution bound for formal power series. -/
lemma abs_coeff_mul_le {f g : PS} {n : ℕ} {A B : ℤ}
    (hB : 0 ≤ B)
    (hf : (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d f|) ≤ A)
    (hg : ∀ d ≤ n, |PowerSeries.coeff d g| ≤ B) :
    |PowerSeries.coeff n (f * g)| ≤ A * B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  calc
    |∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff (n - d) g|
        ≤ ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d f * PowerSeries.coeff (n - d) g| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d f| * |PowerSeries.coeff (n - d) g| := by
          apply Finset.sum_congr rfl; intro d _; exact abs_mul _ _
    _ ≤ ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d f| * B := by
          apply Finset.sum_le_sum; intro d hd
          have hdn : n - d ≤ n := Nat.sub_le _ _
          exact mul_le_mul_of_nonneg_left (hg (n - d) hdn) (abs_nonneg _)
    _ = (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d f|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ A * B := mul_le_mul_of_nonneg_right hf hB

/-- Helper: `L1` norm of `1 + infSum (fun j => C ((-1)^(j+1)) * (qX^(e1 j) + qX^(e2 j)))`
when `m ≤ j → n < e1 j ∧ n < e2 j`. -/
lemma l1_norm_signed_pair_sum {e1 e2 : ℕ → ℕ} {n m : ℕ}
    (hge : ∀ j, j ≤ e1 j ∧ j ≤ e2 j)
    (hcut : ∀ j, m ≤ j → n < e1 j ∧ n < e2 j) :
    (∑ d ∈ Finset.range (n + 1),
      |PowerSeries.coeff d (1 + infSum (fun j =>
        PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j))))|) ≤
      1 + 2 * (m : ℤ) := by
  let S : PS := infSum (fun j =>
    PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j)))
  have htri : ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d (1 + S)| ≤
      (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d (1 : PS)|) +
      (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d S|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro d _
    rw [map_add]; exact abs_add_le _ _
  have h1 : ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d (1 : PS)| = 1 := by
    have hpt : ∀ d ∈ Finset.range (n + 1), |PowerSeries.coeff d (1 : PS)| = if d = 0 then 1 else 0 := by
      intro d _; rw [PowerSeries.coeff_one]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
    simp
  have hS : ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d S| ≤ 2 * (m : ℤ) := by
    have hstep1 : ∀ d ∈ Finset.range (n + 1),
        |PowerSeries.coeff d S| ≤
          ∑ j ∈ Finset.range m,
            ((if d = e1 j then (1 : ℤ) else 0) + (if d = e2 j then (1 : ℤ) else 0)) := by
      intro d hd
      have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      dsimp only [S]; unfold infSum; rw [PowerSeries.coeff_mk]
      have hcut_d : ∑ j ∈ Finset.range (d + 1),
            PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j))) =
          ∑ j ∈ Finset.range m,
            PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j))) := by
        by_cases hmd : m ≤ d + 1
        · symm
          apply Finset.sum_subset (Finset.range_mono hmd)
          intro j _ hjm
          have hjge : m ≤ j := by simp only [Finset.mem_range] at hjm; omega
          have ⟨hgt1, hgt2⟩ := hcut j hjge
          rw [PowerSeries.coeff_C_mul, map_add]
          have hne1 : d ≠ e1 j := by omega
          have hne2 : d ≠ e2 j := by omega
          simp [qX, PowerSeries.coeff_X_pow, hne1, hne2]
        · apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ m))
          intro j _ hjd
          have hjgt : d < j := by simp only [Finset.mem_range] at hjd; omega
          have ⟨h1, h2⟩ := hge j
          rw [PowerSeries.coeff_C_mul, map_add]
          have hne1 : d ≠ e1 j := by omega
          have hne2 : d ≠ e2 j := by omega
          simp [qX, PowerSeries.coeff_X_pow, hne1, hne2]
      rw [hcut_d]
      calc
        |∑ j ∈ Finset.range m,
            PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j)))|
            ≤ ∑ j ∈ Finset.range m,
                |PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ (e1 j) + qX ^ (e2 j)))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range m,
              ((if d = e1 j then (1 : ℤ) else 0) + (if d = e2 j then (1 : ℤ) else 0)) := by
            apply Finset.sum_le_sum; intro j _
            rw [PowerSeries.coeff_C_mul, map_add, abs_mul]
            have habs1 : |(-1 : ℤ) ^ (j + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
            rw [habs1, one_mul]
            have hle := abs_add_le (PowerSeries.coeff d (qX ^ (e1 j))) (PowerSeries.coeff d (qX ^ (e2 j)))
            simp only [qX, PowerSeries.coeff_X_pow] at hle ⊢
            have ha1 : |(if d = e1 j then (1 : ℤ) else 0)| = if d = e1 j then (1 : ℤ) else 0 := by
              split_ifs <;> simp
            have ha2 : |(if d = e2 j then (1 : ℤ) else 0)| = if d = e2 j then (1 : ℤ) else 0 := by
              split_ifs <;> simp
            rwa [ha1, ha2] at hle
    calc
      ∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d S|
          ≤ ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range m,
              ((if d = e1 j then (1 : ℤ) else 0) + (if d = e2 j then (1 : ℤ) else 0)) :=
            Finset.sum_le_sum hstep1
      _ = ∑ j ∈ Finset.range m, ∑ d ∈ Finset.range (n + 1),
            ((if d = e1 j then (1 : ℤ) else 0) + (if d = e2 j then (1 : ℤ) else 0)) :=
            Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range m, (2 : ℤ) := by
            apply Finset.sum_le_sum; intro j _
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            split_ifs <;> omega
      _ = 2 * (m : ℤ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

lemma l1_norm_P_inf (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d P_inf|) ≤ 1 + 2 * (Nat.sqrt n : ℤ) := by
  rw [euler_pentagonal_P]
  apply l1_norm_signed_pair_sum (m := Nat.sqrt n)
  · intro j
    have h1 : j ≤ (j + 1) * (3 * (j + 1) - 1) := by
      have : 2 ≤ 3 * (j + 1) - 1 := by omega
      nlinarith
    have h2 : j ≤ (j + 1) * (3 * (j + 1) + 1) := by nlinarith
    exact ⟨h1, h2⟩
  · intro j hj
    have hsq : n < (j + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt n
      have h1 : Nat.sqrt n + 1 ≤ j + 1 := by omega
      have h2 : (Nat.sqrt n + 1) ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      rw [sq] at h2; omega
    have h1 : (j + 1) ^ 2 ≤ (j + 1) * (3 * (j + 1) - 1) := by
      have : j + 1 ≤ 3 * (j + 1) - 1 := by omega
      rw [sq]; exact Nat.mul_le_mul_left _ this
    have h2 : (j + 1) ^ 2 ≤ (j + 1) * (3 * (j + 1) + 1) := by nlinarith
    exact ⟨by omega, by omega⟩

lemma l1_norm_P4_inf (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d P4_inf|) ≤ 1 + (Nat.sqrt n : ℤ) := by
  rw [euler_pentagonal_P4]
  have h := l1_norm_signed_pair_sum
    (e1 := fun j => 2 * (j + 1) * (3 * (j + 1) - 1))
    (e2 := fun j => 2 * (j + 1) * (3 * (j + 1) + 1))
    (n := n) (m := Nat.sqrt n / 2)
    (fun j => by
      have : 2 ≤ 3 * (j + 1) - 1 := by omega
      exact ⟨by nlinarith, by nlinarith⟩)
    (fun j hj => by
      have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have h2j : Nat.sqrt n + 1 ≤ 2 * (j + 1) := by omega
      have h4 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 * (j + 1)) * (2 * (j + 1)) :=
        Nat.mul_le_mul h2j h2j
      have h1 : (2 * (j + 1)) * (2 * (j + 1)) ≤ 2 * (j + 1) * (3 * (j + 1) - 1) := by
        have : 2 * (j + 1) ≤ 3 * (j + 1) - 1 := by omega
        exact Nat.mul_le_mul_left _ this
      have h2 : (2 * (j + 1)) * (2 * (j + 1)) ≤ 2 * (j + 1) * (3 * (j + 1) + 1) := by nlinarith
      exact ⟨by omega, by omega⟩)
  have hdiv : 2 * ((Nat.sqrt n / 2 : ℕ) : ℤ) ≤ (Nat.sqrt n : ℤ) := by omega
  linarith

lemma l1_norm_K_ser (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), |PowerSeries.coeff d K_ser|) ≤ 1 + 2 * (Nat.sqrt n : ℤ) := by
  unfold K_ser
  apply l1_norm_signed_pair_sum (m := Nat.sqrt n)
  · intro j
    have h1 : (j + 1) ^ 2 ≤ 2 * (j + 1) ^ 2 - (j + 1) := by
      have : (j + 1) ≤ (j + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      omega
    exact ⟨by nlinarith, by nlinarith⟩
  · intro j hj
    have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hj1 : Nat.sqrt n + 1 ≤ j + 1 := by omega
    have hle : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (j + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hj1 hj1
    have h1 : (j + 1) ^ 2 ≤ 2 * (j + 1) ^ 2 - (j + 1) := by
      have : j + 1 ≤ (j + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      omega
    exact ⟨by omega, by nlinarith⟩

/-- Every coefficient of `P4_inf` has absolute value at most `1`. -/
lemma abs_coeff_P4_inf_le_one (d : ℕ) : |PowerSeries.coeff d P4_inf| ≤ 1 := by
  rw [euler_pentagonal_P4]
  let e1 : ℕ → ℕ := fun j => 2 * (j + 1) * (3 * (j + 1) - 1)
  let e2 : ℕ → ℕ := fun j => 2 * (j + 1) * (3 * (j + 1) + 1)
  have hlt_pair : ∀ j, e1 j < e2 j := fun j => by
    dsimp only [e1, e2]
    have h1 : 3 * (j + 1) - 1 < 3 * (j + 1) + 1 := by omega
    exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have hlt_next : ∀ j, e2 j < e1 (j + 1) := fun j => by
    dsimp only [e1, e2]
    have h1 : 3 * (j + 1 + 1) - 1 = 3 * j + 5 := by omega
    rw [h1]; nlinarith
  have hmono : ∀ a b, a < b → e2 a < e1 b := by
    intro a b hab
    have : ∀ k, e2 a < e1 (a + 1 + k) := by
      intro k
      induction k with
      | zero => simpa using hlt_next a
      | succ k ih =>
        have h1 : e1 (a + 1 + k) < e2 (a + 1 + k) := hlt_pair _
        have h2 : e2 (a + 1 + k) < e1 (a + 1 + k + 1) := hlt_next _
        have h3 : a + 1 + (k + 1) = a + 1 + k + 1 := by omega
        rw [h3]; omega
    have hb : b = a + 1 + (b - a - 1) := by omega
    rw [hb]; exact this (b - a - 1)
  have he1_pos : ∀ j, 0 < e1 j := fun j => by
    dsimp only [e1]
    exact Nat.mul_pos (by omega) (by omega)
  rw [map_add]
  unfold infSum; rw [PowerSeries.coeff_mk]
  by_cases hd0 : d = 0
  · subst hd0
    have hsum0 : ∑ j ∈ Finset.range 1,
        PowerSeries.coeff 0 (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ e1 j + qX ^ e2 j)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [PowerSeries.coeff_C_mul, map_add]
      have h1 : (0 : ℕ) ≠ e1 j := by have := he1_pos j; omega
      have h2 : (0 : ℕ) ≠ e2 j := by have := he1_pos j; have := hlt_pair j; omega
      simp [qX, PowerSeries.coeff_X_pow, h1, h2]
    rw [hsum0, add_zero, PowerSeries.coeff_one]; simp
  · simp only [PowerSeries.coeff_one, hd0, ↓reduceIte, zero_add]
    change |∑ j ∈ Finset.range (d + 1),
        PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ e1 j + qX ^ e2 j))| ≤ 1
    by_cases hex : ∃ j ∈ Finset.range (d + 1), d = e1 j ∨ d = e2 j
    · rcases hex with ⟨j, hj, hdj⟩
      rw [Finset.sum_eq_single j]
      · rw [PowerSeries.coeff_C_mul, map_add, abs_mul]
        have habs : |(-1 : ℤ) ^ (j + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
        rw [habs, one_mul]
        rcases hdj with h1 | h2
        · have hne2 : d ≠ e2 j := by have := hlt_pair j; omega
          have hc1 : PowerSeries.coeff d (qX ^ e1 j) = 1 := by simp [qX, PowerSeries.coeff_X_pow, h1]
          have hc2 : PowerSeries.coeff d (qX ^ e2 j) = 0 := by simp [qX, PowerSeries.coeff_X_pow, hne2]
          rw [hc1, hc2]; norm_num
        · have hne1 : d ≠ e1 j := by have := hlt_pair j; omega
          have hc1 : PowerSeries.coeff d (qX ^ e1 j) = 0 := by simp [qX, PowerSeries.coeff_X_pow, hne1]
          have hc2 : PowerSeries.coeff d (qX ^ e2 j) = 1 := by simp [qX, PowerSeries.coeff_X_pow, h2]
          rw [hc1, hc2]; norm_num
      · intro k _ hkj
        rw [PowerSeries.coeff_C_mul, map_add]
        have hne : d ≠ e1 k ∧ d ≠ e2 k := by
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have := hmono k j hlt; have := hlt_pair k; have := hlt_pair j; omega
          · have := hmono j k hgt; have := hlt_pair k; have := hlt_pair j; omega
        have hc1 : PowerSeries.coeff d (qX ^ e1 k) = 0 := by simp [qX, PowerSeries.coeff_X_pow, hne.1]
        have hc2 : PowerSeries.coeff d (qX ^ e2 k) = 0 := by simp [qX, PowerSeries.coeff_X_pow, hne.2]
        rw [hc1, hc2]; ring
      · intro h; exact absurd hj h
    · have h0 : ∑ j ∈ Finset.range (d + 1),
          PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * (qX ^ e1 j + qX ^ e2 j)) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hne : d ≠ e1 j ∧ d ≠ e2 j := not_or.mp (fun h => hex ⟨j, hj, h⟩)
        rw [PowerSeries.coeff_C_mul, map_add]
        have hc1 : PowerSeries.coeff d (qX ^ e1 j) = 0 := by simp [qX, PowerSeries.coeff_X_pow, hne.1]
        have hc2 : PowerSeries.coeff d (qX ^ e2 j) = 0 := by simp [qX, PowerSeries.coeff_X_pow, hne.2]
        rw [hc1, hc2]; ring
      rw [h0]; norm_num

/-- Pointwise bound `|coeff d C1_ser| ≤ 2 * (Nat.sqrt d + 1)`. -/
lemma abs_coeff_C1_ser_le (d : ℕ) :
    |PowerSeries.coeff d C1_ser| ≤ 2 * ((Nat.sqrt d : ℤ) + 1) := by
  have hinner : ∀ j r : ℕ, |PowerSeries.coeff r (C1_inner j)| ≤ 2 := by
    intro j r
    have hinj : ∀ u1 u2 : ℕ, u1 * (u1 + 1) / 2 = u2 * (u2 + 1) / 2 → u1 = u2 := by
      intro u1 u2 h
      rcases two_dvd_mul_pred (u1 + 1) with ⟨a, ha⟩
      rcases two_dvd_mul_pred (u2 + 1) with ⟨b, hb⟩
      rw [Nat.add_sub_cancel] at ha hb
      have h1 : u1 * (u1 + 1) / 2 = a := by rw [mul_comm, ha, Nat.mul_div_cancel_left _ (by omega)]
      have h2 : u2 * (u2 + 1) / 2 = b := by rw [mul_comm, hb, Nat.mul_div_cancel_left _ (by omega)]
      have hmul : (u1 + 1) * u1 = (u2 + 1) * u2 := by omega
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have htri_abs : ∀ u : ℕ, |triSign (u : ℤ)| = 1 := fun u => by
      unfold triSign; split_ifs <;> simp
    unfold C1_inner
    rw [map_add, PowerSeries.coeff_C_mul]
    have h2mul : PowerSeries.coeff r (2 * ∑ u ∈ Finset.range j,
        PowerSeries.C (triSign u) * qX ^ (u * (u + 1) / 2)) =
        2 * ∑ u ∈ Finset.range j,
          PowerSeries.coeff r (PowerSeries.C (triSign u) * qX ^ (u * (u + 1) / 2)) := by
      change PowerSeries.coeff r (PowerSeries.C (2 : ℤ) * _) = _
      rw [PowerSeries.coeff_C_mul, map_sum]
    rw [h2mul]
    by_cases hjr : r = j * (j + 1) / 2
    · have hsum0 : ∑ u ∈ Finset.range j,
          PowerSeries.coeff r (PowerSeries.C (triSign u) * qX ^ (u * (u + 1) / 2)) = 0 := by
        apply Finset.sum_eq_zero; intro u hu
        have huj : u < j := Finset.mem_range.mp hu
        have hne : r ≠ u * (u + 1) / 2 := fun h => absurd (hinj u j (h.symm.trans hjr)) (by omega)
        rw [PowerSeries.coeff_C_mul]; simp [qX, PowerSeries.coeff_X_pow, hne]
      rw [hsum0, mul_zero, add_zero]
      simp only [qX, PowerSeries.coeff_X_pow, hjr, ↓reduceIte, mul_one, htri_abs]
      omega
    · have hterm0 : PowerSeries.coeff r (qX ^ (j * (j + 1) / 2)) = 0 := by
        simp [qX, PowerSeries.coeff_X_pow, hjr]
      rw [hterm0, mul_zero, zero_add]
      by_cases hex : ∃ u ∈ Finset.range j, r = u * (u + 1) / 2
      · rcases hex with ⟨u, hu, heq⟩
        rw [Finset.sum_eq_single u]
        · rw [PowerSeries.coeff_C_mul]
          have hc : PowerSeries.coeff r (qX ^ (u * (u + 1) / 2)) = 1 := by
            simp [qX, PowerSeries.coeff_X_pow, heq]
          rw [hc, mul_one, abs_mul, htri_abs]; norm_num
        · intro k _ hku
          have hne : r ≠ k * (k + 1) / 2 := fun h => hku (hinj k u (h.symm.trans heq))
          rw [PowerSeries.coeff_C_mul]; simp [qX, PowerSeries.coeff_X_pow, hne]
        · intro h; exact absurd hu h
      · have hsum0 : ∑ u ∈ Finset.range j,
            PowerSeries.coeff r (PowerSeries.C (triSign u) * qX ^ (u * (u + 1) / 2)) = 0 := by
          apply Finset.sum_eq_zero; intro u hu
          have hne : r ≠ u * (u + 1) / 2 := fun h => hex ⟨u, hu, h⟩
          rw [PowerSeries.coeff_C_mul]; simp [qX, PowerSeries.coeff_X_pow, hne]
        rw [hsum0]; norm_num
  rw [C1_eq_sum]
  unfold infSum; rw [PowerSeries.coeff_mk]
  have hcut : ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff d (qX ^ (j * (j + 1)) * C1_inner j) =
      ∑ j ∈ Finset.range (Nat.sqrt d + 1), PowerSeries.coeff d (qX ^ (j * (j + 1)) * C1_inner j) := by
    have hle : Nat.sqrt d + 1 ≤ d + 1 := Nat.succ_le_succ (Nat.sqrt_le_self d)
    symm
    apply Finset.sum_subset (Finset.range_mono hle)
    intro j _ hj
    have hjgt : Nat.sqrt d + 1 ≤ j := by simp only [Finset.mem_range] at hj; omega
    have hsq : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
    have hlt : d < j * (j + 1) := by nlinarith
    exact coeff_X_pow_mul_zero _ hlt
  rw [hcut]
  calc
    |∑ j ∈ Finset.range (Nat.sqrt d + 1), PowerSeries.coeff d (qX ^ (j * (j + 1)) * C1_inner j)|
        ≤ ∑ j ∈ Finset.range (Nat.sqrt d + 1), |PowerSeries.coeff d (qX ^ (j * (j + 1)) * C1_inner j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (Nat.sqrt d + 1), (2 : ℤ) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hle : j * (j + 1) ≤ d
          · have hdeq : d = (d - j * (j + 1)) + j * (j + 1) := by omega
            conv_lhs => rw [hdeq]
            rw [show qX ^ (j * (j + 1)) = PowerSeries.X ^ (j * (j + 1)) from rfl,
              PowerSeries.coeff_X_pow_mul]
            exact hinner j _
          · rw [coeff_X_pow_mul_zero _ (by omega)]; norm_num
    _ = 2 * ((Nat.sqrt d : ℤ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Upper bound `|coeff n (P_inf * C1_ser)| ≤ 12 * n` for `n >= 1`. -/
lemma abs_coeff_P_mul_C1_le {n : ℕ} (hn : 1 ≤ n) :
    |PowerSeries.coeff n (P_inf * C1_ser)| ≤ 12 * (n : ℤ) := by
  have h := abs_coeff_mul_le (f := P_inf) (g := C1_ser) (n := n)
    (A := 1 + 2 * (Nat.sqrt n : ℤ)) (B := 2 * ((Nat.sqrt n : ℤ) + 1))
    (by positivity) (l1_norm_P_inf n)
    (fun d hd => by
      have h1 := abs_coeff_C1_ser_le d
      have h2 : Nat.sqrt d ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hd
      have h2' : (Nat.sqrt d : ℤ) ≤ (Nat.sqrt n : ℤ) := Int.ofNat_le.mpr h2
      linarith)
  have hsq : (Nat.sqrt n : ℤ) * (Nat.sqrt n : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast Nat.sqrt_le n
  have hle : (Nat.sqrt n : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.sqrt_le_self n)
  nlinarith

/-- Upper bound `|coeff n (P4_inf ^ 2 * K_ser)| ≤ 6 * n` for `n >= 1`. -/
lemma abs_coeff_P4_sq_mul_K_le {n : ℕ} (hn : 1 ≤ n) :
    |PowerSeries.coeff n (P4_inf ^ 2 * K_ser)| ≤ 6 * (n : ℤ) := by
  have hP4_sq : ∀ d ≤ n, |PowerSeries.coeff d (P4_inf ^ 2)| ≤ 1 + (Nat.sqrt n : ℤ) := by
    intro d hd
    rw [sq]
    have h1 := abs_coeff_mul_le (f := P4_inf) (g := P4_inf) (n := d)
      (A := 1 + (Nat.sqrt d : ℤ)) (B := 1) (by norm_num) (l1_norm_P4_inf d)
      (fun r _ => abs_coeff_P4_inf_le_one r)
    have h2 : (Nat.sqrt d : ℤ) ≤ (Nat.sqrt n : ℤ) := Int.ofNat_le.mpr (Nat.sqrt_le_sqrt hd)
    linarith
  rw [mul_comm]
  have h := abs_coeff_mul_le (f := K_ser) (g := P4_inf ^ 2) (n := n)
    (A := 1 + 2 * (Nat.sqrt n : ℤ)) (B := 1 + (Nat.sqrt n : ℤ))
    (by positivity) (l1_norm_K_ser n) hP4_sq
  have hsq : (Nat.sqrt n : ℤ) * (Nat.sqrt n : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast Nat.sqrt_le n
  have hle : (Nat.sqrt n : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.sqrt_le_self n)
  nlinarith

/-- Bounds on coefficients of `J_ser ^ 2`: `coeff 0 = 1` and `0 ≤ coeff d ≤ d + 1`. -/
lemma coeff_J_sq_zero : PowerSeries.coeff 0 (J_ser ^ 2) = 1 := by
  rw [sq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_J_zero, one_mul]

lemma coeff_J_sq_nonneg (d : ℕ) : 0 ≤ PowerSeries.coeff d (J_ser ^ 2) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i J_ser * PowerSeries.coeff j J_ser)]
  apply Finset.sum_nonneg; intro i _
  exact mul_nonneg (coeff_J_nonneg _) (coeff_J_nonneg _)

lemma coeff_J_sq_le (d : ℕ) : PowerSeries.coeff d (J_ser ^ 2) ≤ (d : ℤ) + 1 := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i J_ser * PowerSeries.coeff j J_ser)]
  calc
    ∑ i ∈ Finset.range (d + 1), PowerSeries.coeff i J_ser * PowerSeries.coeff (d - i) J_ser
        ≤ ∑ i ∈ Finset.range (d + 1), (1 : ℤ) := by
          apply Finset.sum_le_sum; intro i _
          have h1 := coeff_J_nonneg i
          have h2 := coeff_J_le_one i
          have h3 := coeff_J_nonneg (d - i)
          have h4 := coeff_J_le_one (d - i)
          nlinarith
    _ = (d : ℤ) + 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Inductive exponential domination: `26 * (k^2 + 11*k + 44) + 2 ≤ 2^(k - 1)` for all `k >= 15`. -/
lemma exp_beats_linear {k : ℕ} (hk : 15 ≤ k) :
    26 * ((k : ℤ) ^ 2 + 11 * k + 44) + 2 ≤ (2 : ℤ) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : (2 : ℤ) ^ (m + 1 - 1) = 2 * (2 : ℤ) ^ (m - 1) := by
      have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [h1, pow_succ]; ring
    rw [hpow]
    push_cast
    nlinarith

/-- Master asymptotic theorem for `H1_ser`: given the small-index `b_ser` verification
(`0 ≤ coeff m b_ser` for `24 ≤ m < 70`, `0 ≤ coeff 0 b_ser`, and total negative mass `≥ -8` on `1..23`),
every coefficient of `H1_ser` at degree `n >= 400` is nonnegative! -/
theorem H1_coeff_nonneg_of_ge_400
    (hb0 : 0 ≤ PowerSeries.coeff 0 b_ser)
    (hb_neg : -8 ≤ ∑ m ∈ Finset.Icc 1 23, min 0 (PowerSeries.coeff m b_ser))
    (hb_mid : ∀ m, 24 ≤ m → m < 70 → 0 ≤ PowerSeries.coeff m b_ser)
    {n : ℕ} (hn : 400 ≤ n) :
    0 ≤ PowerSeries.coeff n H1_ser := by
  have hb_ge24 : ∀ m, 24 ≤ m → 0 ≤ PowerSeries.coeff m b_ser := fun m hm =>
    if hlt : m < 70 then hb_mid m hm hlt else coeff_b_ser_nonneg_of_ge_70 (by omega)
  -- Lower bound `coeff n (b_ser * J_ser ^ 2) ≥ coeff n b_ser - 8 * n`
  have hbJ : PowerSeries.coeff n b_ser - 8 * (n : ℤ) ≤
      PowerSeries.coeff n (b_ser * J_ser ^ 2) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i b_ser * PowerSeries.coeff j (J_ser ^ 2))]
    rw [Finset.sum_range_succ, Nat.sub_self, coeff_J_sq_zero, mul_one]
    have hsplit : n = 24 + (n - 24) := by omega
    have hlow : -8 * (n : ℤ) ≤
        ∑ m ∈ Finset.range n, PowerSeries.coeff m b_ser * PowerSeries.coeff (n - m) (J_ser ^ 2) := by
      have hge24_sum :
          ∑ m ∈ Finset.range 24, PowerSeries.coeff m b_ser * PowerSeries.coeff (n - m) (J_ser ^ 2) ≤
          ∑ m ∈ Finset.range n, PowerSeries.coeff m b_ser * PowerSeries.coeff (n - m) (J_ser ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intro m _ hnot
        have hm24 : 24 ≤ m := by simp only [Finset.mem_range] at hnot; omega
        exact mul_nonneg (hb_ge24 m hm24) (coeff_J_sq_nonneg _)
      have h24_bound : -8 * (n : ℤ) ≤
          ∑ m ∈ Finset.range 24, PowerSeries.coeff m b_ser * PowerSeries.coeff (n - m) (J_ser ^ 2) := by
        rw [Finset.sum_range_succ']
        have h0_nonneg : 0 ≤ PowerSeries.coeff 0 b_ser * PowerSeries.coeff (n - 0) (J_ser ^ 2) :=
          mul_nonneg hb0 (coeff_J_sq_nonneg _)
        have h1_23 : ∑ m ∈ Finset.range 23,
            PowerSeries.coeff (m + 1) b_ser * PowerSeries.coeff (n - (m + 1)) (J_ser ^ 2) =
            ∑ m ∈ Finset.Icc 1 23,
              PowerSeries.coeff m b_ser * PowerSeries.coeff (n - m) (J_ser ^ 2) := by
          apply Finset.sum_nbij (fun m => m + 1)
          · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
          · intro a _ b _ h; dsimp only at h; omega
          · intro y hy
            simp only [Finset.mem_coe, Finset.mem_Icc] at hy
            exact ⟨y - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
          · intro _ _; rfl
        rw [h1_23]
        have hterm : ∀ m ∈ Finset.Icc 1 23,
            min 0 (PowerSeries.coeff m b_ser) * (n : ℤ) ≤
              PowerSeries.coeff m b_ser * PowerSeries.coeff (n - m) (J_ser ^ 2) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hJnn := coeff_J_sq_nonneg (n - m)
          have hJle : PowerSeries.coeff (n - m) (J_ser ^ 2) ≤ (n : ℤ) := by
            have := coeff_J_sq_le (n - m)
            have hsub : ((n - m : ℕ) : ℤ) + 1 ≤ (n : ℤ) := by omega
            linarith
          by_cases hneg : PowerSeries.coeff m b_ser ≤ 0
          · have hmin : min 0 (PowerSeries.coeff m b_ser) = PowerSeries.coeff m b_ser :=
              min_eq_right hneg
            rw [hmin]
            nlinarith
          · have hpos : 0 ≤ PowerSeries.coeff m b_ser := by omega
            have hmin : min 0 (PowerSeries.coeff m b_ser) = 0 := min_eq_left hpos
            rw [hmin, zero_mul]
            exact mul_nonneg hpos hJnn
        have hsum_le := Finset.sum_le_sum hterm
        rw [← Finset.sum_mul] at hsum_le
        have hmul : -8 * (n : ℤ) ≤ (∑ m ∈ Finset.Icc 1 23, min 0 (PowerSeries.coeff m b_ser)) * (n : ℤ) :=
          mul_le_mul_of_nonneg_right hb_neg (by omega)
        linarith
      linarith
    linarith
  -- Choose maximal `k >= 15` with `k^2 + 9*k + 34 ≤ 2*(n/2)`
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k => k ^ 2 + 9 * k + 34 ≤ 2 * (n / 2))
  have h15_mem : 15 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]; omega
  have hSne : S.Nonempty := ⟨15, h15_mem⟩
  let k : ℕ := S.max' hSne
  have hk_mem : k ∈ S := Finset.max'_mem S hSne
  have hk_ge15 : 15 ≤ k := Finset.le_max' S 15 h15_mem
  have hk_le_u : k ^ 2 + 9 * k + 34 ≤ 2 * (n / 2) := (Finset.mem_filter.mp hk_mem).2
  have hdiv_le : 2 * (n / 2) ≤ n := by omega
  have hdiv_ge : n ≤ 2 * (n / 2) + 1 := by omega
  have hk_max : 2 * (n / 2) < (k + 1) ^ 2 + 9 * (k + 1) + 34 := by
    by_contra hlt
    have hle : (k + 1) ^ 2 + 9 * (k + 1) + 34 ≤ 2 * (n / 2) := by omega
    have hk1_mem : k + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by nlinarith, hle⟩
    have := Finset.le_max' S (k + 1) hk1_mem
    omega
  have hn_le : (n : ℤ) ≤ (k : ℤ) ^ 2 + 11 * k + 44 := by
    have : n ≤ k ^ 2 + 11 * k + 44 := by nlinarith
    exact_mod_cast this
  have hM := coeff_M_ser_lower (k := k) (u := n / 2) (by omega) hk_le_u
  have hbM := coeff_b_ser_ge_M_sub_two n (by omega)
  have hP4K := (abs_le.mp (abs_coeff_P4_sq_mul_K_le (n := n) (by omega))).1
  have hPC1 := (abs_le.mp (abs_coeff_P_mul_C1_le (n := n) (by omega))).2
  have hexp := exp_beats_linear hk_ge15
  rw [H1_decomposition, map_sub, map_add]
  linarith

end Tripod
