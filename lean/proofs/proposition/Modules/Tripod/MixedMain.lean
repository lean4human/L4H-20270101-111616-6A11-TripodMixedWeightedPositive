import Target
import Tripod.FiniteCheck

open scoped BigOperators

namespace Tripod

lemma tripodGeometric_eq_geom (sign : ℤ) (step : ℕ) :
    tripodGeometric sign step = geom sign step := rfl

lemma eqMod_P4_target (d : ℕ) :
    EqMod d P4_inf
      (∏ j ∈ Finset.range (d + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * (j + 1)))) := by
  have h4 : PowerSeries.coeff 0 (qX ^ 4) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hmod := infProd_eqMod_prod_range (prodStable_qPoch h4 (by omega : 1 ≤ 4))
    (N := d) (M := d + 1) (by omega)
  have hprod : (∏ j ∈ Finset.range (d + 1), (1 - qX ^ 4 * qX ^ (4 * j))) =
      ∏ j ∈ Finset.range (d + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (4 * (j + 1))) := by
    apply Finset.prod_congr rfl; intro j _
    change 1 - qX ^ 4 * qX ^ (4 * j) = 1 - qX ^ (4 * (j + 1))
    rw [← pow_add]; congr 2; ring
  rw [hprod] at hmod
  exact hmod

lemma eqMod_invQPochInfMon_range (c step d : ℕ) (hc : 1 ≤ c) (hstep : 1 ≤ step) :
    EqMod d (invQPochInfMon 1 c step)
      (∏ j ∈ Finset.range (d + 1), geom 1 (c + step * j)) := by
  have hstab : ProdStable (fun j => geom 1 (c + step * j)) := by
    intro N t ht
    unfold geom
    rw [PowerSeries.coeff_mk]
    by_cases ht0 : t = 0
    · subst ht0; simp [PowerSeries.coeff_one]
    · have hlt : t < c + step * N := by nlinarith
      have hndvd : ¬ (c + step * N ∣ t) := Nat.not_dvd_of_pos_of_lt (by omega) hlt
      simp [hndvd, PowerSeries.coeff_one, ht0]
  exact infProd_eqMod_prod_range hstab (N := d) (M := d + 1) (by omega)

lemma eqMod_W1_target (d : ℕ) :
    EqMod d W1_ser (tripodTrunc 2 1 2 (-1) (-1) 1 d) := by
  intro k hk
  unfold W1_ser tripodTrunc
  have hterm_eq : ∀ m n : ℕ,
      EqMod d
        (qX ^ (m + 2 * n) * invQPochMon (-1) 2 2 m * invQPochMon (-1) 2 2 n *
          invQPochInfMon 1 (2 * (m + n) + 1) 2)
        ((PowerSeries.X : PowerSeries ℤ) ^ (1 * m + 2 * n) *
          (∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1))) *
          (∏ j ∈ Finset.range n, tripodGeometric (-1) (2 * (j + 1))) *
          (∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1))) := by
    intro m n
    have h1 : (qX ^ (m + 2 * n) : PS) = (PowerSeries.X : PowerSeries ℤ) ^ (1 * m + 2 * n) := by
      simp [qX]
    have h2 : invQPochMon (-1) 2 2 m = ∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1)) := by
      unfold invQPochMon
      apply Finset.prod_congr rfl; intro j _
      rw [tripodGeometric_eq_geom]; congr 1; ring
    have h3 : invQPochMon (-1) 2 2 n = ∏ j ∈ Finset.range n, tripodGeometric (-1) (2 * (j + 1)) := by
      unfold invQPochMon
      apply Finset.prod_congr rfl; intro j _
      rw [tripodGeometric_eq_geom]; congr 1; ring
    have h4 : EqMod d (invQPochInfMon 1 (2 * (m + n) + 1) 2)
        (∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1)) := by
      have hm := eqMod_invQPochInfMon_range (2 * (m + n) + 1) 2 d (by omega) (by omega)
      have heq : (∏ j ∈ Finset.range (d + 1), geom 1 (2 * (m + n) + 1 + 2 * j)) =
          ∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1) := by
        apply Finset.prod_congr rfl; intro j _
        rw [tripodGeometric_eq_geom]; congr 1; ring
      rwa [heq] at hm
    rw [h1, h2, h3]
    exact eqMod_mul (eqMod_refl d _) h4
  have hzero_term : ∀ m n : ℕ, k < m + 2 * n →
      PowerSeries.coeff k
        ((PowerSeries.X : PowerSeries ℤ) ^ (1 * m + 2 * n) *
          (∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1))) *
          (∏ j ∈ Finset.range n, tripodGeometric (-1) (2 * (j + 1))) *
          (∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1))) = 0 := by
    intro m n hlt
    rw [mul_assoc, mul_assoc]
    exact coeff_X_pow_mul_zero _ (by omega)
  simp only [infSum, PowerSeries.coeff_mk, map_sum]
  have hinner : ∀ m ∈ Finset.range (k + 1),
      (∑ n ∈ Finset.range (k + 1),
        PowerSeries.coeff k
          (qX ^ (m + 2 * n) * invQPochMon (-1) 2 2 m * invQPochMon (-1) 2 2 n *
            invQPochInfMon 1 (2 * (m + n) + 1) 2)) =
      ∑ n ∈ Finset.range (d + 1),
        PowerSeries.coeff k
          ((PowerSeries.X : PowerSeries ℤ) ^ (1 * m + 2 * n) *
            (∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1))) *
            (∏ j ∈ Finset.range n, tripodGeometric (-1) (2 * (j + 1))) *
            (∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1))) := by
    intro m _
    calc
      (∑ n ∈ Finset.range (k + 1),
        PowerSeries.coeff k
          (qX ^ (m + 2 * n) * invQPochMon (-1) 2 2 m * invQPochMon (-1) 2 2 n *
            invQPochInfMon 1 (2 * (m + n) + 1) 2))
          = ∑ n ∈ Finset.range (k + 1),
              PowerSeries.coeff k
                ((PowerSeries.X : PowerSeries ℤ) ^ (1 * m + 2 * n) *
                  (∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1))) *
                  (∏ j ∈ Finset.range n, tripodGeometric (-1) (2 * (j + 1))) *
                  (∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1))) := by
            apply Finset.sum_congr rfl; intro n _
            exact hterm_eq m n k hk
      _ = ∑ n ∈ Finset.range (d + 1),
              PowerSeries.coeff k
                ((PowerSeries.X : PowerSeries ℤ) ^ (1 * m + 2 * n) *
                  (∏ j ∈ Finset.range m, tripodGeometric (-1) (2 * (j + 1))) *
                  (∏ j ∈ Finset.range n, tripodGeometric (-1) (2 * (j + 1))) *
                  (∏ j ∈ Finset.range (d + 1), tripodGeometric 1 (2 * (m + n + j) + 1))) := by
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro n _ hn
            have hnk : k < n := by simp only [Finset.mem_range] at hn; omega
            exact hzero_term m n (by omega)
  rw [Finset.sum_congr rfl hinner]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m _ hm
  have hmk : k < m := by simp only [Finset.mem_range] at hm; omega
  apply Finset.sum_eq_zero; intro n _
  exact hzero_term m n (by omega)

lemma coeff_H1_eq_tripodWeightedCoeff (d : ℕ) :
    PowerSeries.coeff d H1_ser = tripodWeightedCoeff 2 1 2 4 (-1) (-1) 1 d := by
  unfold H1_ser tripodWeightedCoeff
  exact eqMod_mul (eqMod_P4_target d) (eqMod_W1_target d) d le_rfl

/-- Main theorem for the mixed-center weighted tripod series. -/
theorem mixed_weighted_nonneg :
    ∀ n : ℕ, 0 ≤ tripodWeightedCoeff 2 1 2 4 (-1) (-1) 1 n := by
  intro n
  rw [← coeff_H1_eq_tripodWeightedCoeff n]
  exact H1_coeff_nonneg_all n

end Tripod
