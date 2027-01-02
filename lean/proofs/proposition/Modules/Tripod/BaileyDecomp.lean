import Tripod.BaileyCore

open scoped BigOperators

namespace Tripod

/-- Quadratic theta series `U(q) = sum_{u >= 0} (-1)^u q^{2u^2 + u}`. -/
noncomputable def U_ser : PS :=
  infSum (fun u => PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + u))

/-- Quadratic theta series `V(q) = sum_{u >= 0} (-1)^u q^{2u^2 + 3u + 1}`. -/
noncomputable def V_ser : PS :=
  infSum (fun u => PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + 3 * u + 1))

/-- Exact evaluation `A_1(q) = U(q)^2 + V(q)^2`. -/
theorem A1_eq_U_sq_add_V_sq : A1_ser = U_ser ^ 2 + V_ser ^ 2 := by
  let w : ℕ → PS := fun m =>
    qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) * invQPochMon 1 2 2 (2 * m)
  have hA1_w : ∀ m : ℕ,
      qX ^ m * qPoch qX 2 m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1) =
        w m * qPoch (qX ^ 2) 4 m := by
    intro m
    dsimp only [w]
    have h0 : PowerSeries.coeff 0 (qPoch (-(qX ^ 2)) 2 m * qPoch (qX ^ 2) 2 (2 * m)) = 1 := by
      have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
      have hn2 : PowerSeries.coeff 0 (-(qX ^ 2)) = 0 := by rw [map_neg, h2, neg_zero]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_zero_qPoch _ _ _ hn2, coeff_zero_qPoch _ _ _ h2, one_mul]
    apply mul_left_cancel_unit h0
    have hinv1 : qPoch (-(qX ^ 2)) 2 m * invQPochMon (-1) 2 2 m = 1 := by
      have h := qPoch_mul_invQPochMon (-1) 2 2 m (by omega)
      have hrew : PowerSeries.C (-1 : ℤ) * qX ^ 2 = -(qX ^ 2) := by
        rw [map_neg, map_one, neg_mul, one_mul]
      rwa [hrew] at h
    have hinv2 : qPoch (qX ^ 2) 2 (2 * m) * invQPochMon 1 2 2 (2 * m) = 1 := by
      have h := qPoch_mul_invQPochMon 1 2 2 (2 * m) (by omega)
      rwa [map_one, one_mul] at h
    calc
      qPoch (-(qX ^ 2)) 2 m * qPoch (qX ^ 2) 2 (2 * m) *
          (qX ^ m * qPoch qX 2 m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1))
          = qX ^ m * qPoch qX 2 m * geom (-1) (2 * m + 1) * qPoch (qX ^ 2) 2 (2 * m) *
            (qPoch (-(qX ^ 2)) 2 m * invQPochMon (-1) 2 2 m) := by ring
      _ = qX ^ m * qPoch qX 2 m * geom (-1) (2 * m + 1) *
            (qPoch (qX ^ 2) 4 m * (qPoch (qX ^ 2) 2 m * qPoch (-(qX ^ 2)) 2 m)) := by
            rw [hinv1, mul_one, qPoch_two_even_split, qPoch_four_split]
      _ = qX ^ m * (qPoch qX 2 m * qPoch (qX ^ 2) 2 m) * geom (-1) (2 * m + 1) *
            qPoch (qX ^ 2) 4 m * qPoch (-(qX ^ 2)) 2 m *
            (qPoch (qX ^ 2) 2 (2 * m) * invQPochMon 1 2 2 (2 * m)) := by
            rw [hinv2, mul_one]; ring
      _ = qPoch (-(qX ^ 2)) 2 m * qPoch (qX ^ 2) 2 (2 * m) *
            (qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) *
              invQPochMon 1 2 2 (2 * m) * qPoch (qX ^ 2) 4 m) := by
            rw [← qPoch_one_even_split]; ring
  have hA1_S : A1_ser = S_ser 0 +
      infSum (fun k => 2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) * S_ser (k + 1)) := by
    let term : ℕ → ℕ → PS := fun m k =>
      if k < m then
        w m * (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
          qBinom 2 (2 * m) (m + (k + 1)))
      else 0
    have hA1_split : A1_ser =
        infSum (fun m => w m * qBinom 2 (2 * m) m) +
        infSum (fun m => infSum (fun k => term m k)) := by
      rw [← infSum_add]
      unfold A1_ser
      apply infSum_congr
      intro m
      rw [hA1_w m, ← bailey_pair_1 m, mul_add, Finset.mul_sum]
      congr 1
      apply PowerSeries.ext
      intro d
      unfold infSum
      rw [PowerSeries.coeff_mk, map_sum]
      have hcut : ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff d (term m k) =
          ∑ k ∈ Finset.range m, PowerSeries.coeff d (term m k) := by
        by_cases hmd : m ≤ d + 1
        · symm
          apply Finset.sum_subset (Finset.range_mono hmd)
          intro k _ hkm
          have hnot : ¬ (k < m) := by simp only [Finset.mem_range] at hkm; omega
          simp [term, hnot]
        · apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ m))
          intro k hk hkd
          have hlt : k < m := Finset.mem_range.mp hk
          have hgt : d < k := by simp only [Finset.mem_range] at hkd; omega
          dsimp only [term]
          simp only [hlt, ↓reduceIte]
          have : w m * (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
              qBinom 2 (2 * m) (m + (k + 1))) =
              qX ^ (2 * (k + 1) ^ 2) * (w m * (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
                qBinom 2 (2 * m) (m + (k + 1)))) := by ring
          rw [this]
          exact coeff_X_pow_mul_zero _ (by nlinarith)
      rw [hcut]
      apply Finset.sum_congr rfl
      intro k hk
      simp [term, Finset.mem_range.mp hk]
    have hS0 : infSum (fun m => w m * qBinom 2 (2 * m) m) = S_ser 0 := by
      unfold S_ser
      apply infSum_congr
      intro m
      dsimp only [w]
      have hqb := qBinom_mul_invQPochMon_two (n := 2 * m) (k := m) (by omega)
      have h2mm : 2 * m - m = m := by omega
      rw [h2mm] at hqb
      simp only [zero_add, mul_zero]
      calc
        qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) * invQPochMon 1 2 2 (2 * m) *
            qBinom 2 (2 * m) m
            = qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) *
              (qBinom 2 (2 * m) m * invQPochMon 1 2 2 (2 * m)) := by ring
        _ = qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) *
              invQPochMon 1 2 2 m * invQPochMon 1 2 2 m := by rw [hqb]; ring
    rw [hA1_split, hS0, infSum_swap]
    congr 1
    apply infSum_congr
    intro k
    have hst_Sk : SumStable (fun n =>
        qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
          invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * (k + 1) + n)) := by
      intro n d hdn; dsimp only
      rw [mul_assoc (qX ^ (k + 1 + n)), mul_assoc (qX ^ (k + 1 + n)), mul_assoc (qX ^ (k + 1 + n))]
      exact coeff_X_pow_mul_zero _ (by omega)
    unfold S_ser
    rw [infSum_mul_left _ hst_Sk]
    apply PowerSeries.ext
    intro d
    unfold infSum
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hshift : ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (term m k) =
        ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (term (k + 1 + n) k) := by
      by_cases hkd : k + 1 ≤ d + 1
      · have hsplit : d + 1 = (k + 1) + (d - k) := by omega
        rw [hsplit, Finset.sum_range_add]
        have hzero : ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff d (term m k) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hnot : ¬ (k < m) := by simp only [Finset.mem_range] at hm; omega
          simp [term, hnot]
        rw [hzero, zero_add]
        apply Finset.sum_subset (Finset.range_mono (by omega : d - k ≤ k + 1 + (d - k)))
        intro n _ hnd
        have hge : d - k ≤ n := by simp only [Finset.mem_range] at hnd; omega
        have hgt : d < k + 1 + n := by omega
        have hlt : k < k + 1 + n := by omega
        dsimp only [term]
        simp only [hlt, ↓reduceIte]
        have : w (k + 1 + n) * (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
            qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1))) =
            qX ^ (k + 1 + n) * (qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
              invQPochMon 1 2 2 (2 * (k + 1 + n)) *
              (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
                qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1)))) := by dsimp only [w]; ring
        rw [this]
        exact coeff_X_pow_mul_zero _ hgt
      · have hL0 : ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (term m k) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hnot : ¬ (k < m) := by simp only [Finset.mem_range] at hm; omega
          simp [term, hnot]
        have hR0 : ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (term (k + 1 + n) k) = 0 := by
          apply Finset.sum_eq_zero
          intro n _
          have hlt : k < k + 1 + n := by omega
          dsimp only [term]
          simp only [hlt, ↓reduceIte]
          have : w (k + 1 + n) * (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
              qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1))) =
              qX ^ (k + 1 + n) * (qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
                invQPochMon 1 2 2 (2 * (k + 1 + n)) *
                (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
                  qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1)))) := by dsimp only [w]; ring
          rw [this]
          exact coeff_X_pow_mul_zero _ (by omega)
        rw [hL0, hR0]
    rw [hshift]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    have hlt : k < k + 1 + n := by omega
    dsimp only [term, w]
    simp only [hlt, ↓reduceIte]
    have hidx1 : k + 1 + n + (k + 1) = 2 * (k + 1) + n := by ring
    have hidx2 : 2 * (k + 1 + n) - (2 * (k + 1) + n) = n := by omega
    have hqb := qBinom_mul_invQPochMon_two (n := 2 * (k + 1 + n)) (k := 2 * (k + 1) + n) (by omega)
    rw [hidx2] at hqb
    rw [hidx1]
    calc
      qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
          invQPochMon 1 2 2 (2 * (k + 1 + n)) *
          (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
            qBinom 2 (2 * (k + 1 + n)) (2 * (k + 1) + n))
          = 2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
            (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
              (qBinom 2 (2 * (k + 1 + n)) (2 * (k + 1) + n) * invQPochMon 1 2 2 (2 * (k + 1 + n)))) := by
            ring
      _ = 2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) *
            (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
              invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * (k + 1) + n)) := by
            rw [hqb]; ring
  have hA1_double : A1_ser =
      infSum (fun j => qX ^ (j * (j + 1))) +
      infSum (fun k => infSum (fun t =>
        2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
          qX ^ ((k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1)))) := by
    rw [hA1_S]
    have h0 : S_ser 0 = infSum (fun j => qX ^ (j * (j + 1))) := by
      have h := S_ser_eval 0
      simpa using h
    rw [h0]
    congr 1
    apply infSum_congr
    intro k
    have hpow : qX ^ (2 * (k + 1) ^ 2) = qX ^ ((k + 1) ^ 2) * qX ^ ((k + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    have hst : SumStable (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by
      intro t d hdt
      have hne : d ≠ (k + 1 + t) * (k + 1 + t + 1) := by nlinarith
      simp [qX, PowerSeries.coeff_X_pow, hne]
    calc
      2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ (2 * (k + 1) ^ 2) * S_ser (k + 1)
          = (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ ((k + 1) ^ 2)) *
            (qX ^ ((k + 1) ^ 2) * S_ser (k + 1)) := by rw [hpow]; ring
      _ = (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) * qX ^ ((k + 1) ^ 2)) *
            infSum (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by rw [S_ser_eval]
      _ = infSum (fun t =>
            2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
              qX ^ ((k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1))) := by
            rw [infSum_mul_left _ hst]
            apply infSum_congr
            intro t
            rw [pow_add]; ring
  have hU_stable : SumStable (fun u => PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + u)) := by
    intro u d hdu
    have hne : d ≠ 2 * u ^ 2 + u := by nlinarith
    rw [PowerSeries.coeff_C_mul]
    simp [qX, PowerSeries.coeff_X_pow, hne]
  have hV_stable : SumStable (fun u => PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + 3 * u + 1)) := by
    intro u d hdu
    have hne : d ≠ 2 * u ^ 2 + 3 * u + 1 := by nlinarith
    rw [PowerSeries.coeff_C_mul]
    simp [qX, PowerSeries.coeff_X_pow, hne]
  apply PowerSeries.ext
  intro d
  rw [hA1_double, map_add, map_add]
  have hU_sq : PowerSeries.coeff d (U_ser ^ 2) =
      ∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1),
        PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (u + v)) *
          qX ^ (2 * u ^ 2 + u + (2 * v ^ 2 + v))) := by
    have hmul : U_ser ^ 2 = infSum (fun u => infSum (fun v =>
        PowerSeries.C ((-1 : ℤ) ^ (u + v)) * qX ^ (2 * u ^ 2 + u + (2 * v ^ 2 + v)))) := by
      rw [sq]
      unfold U_ser
      rw [infSum_mul_right _ hU_stable]
      apply infSum_congr
      intro u
      rw [infSum_mul_left _ hU_stable]
      apply infSum_congr
      intro v
      rw [pow_add (-1 : ℤ), map_mul, pow_add qX]; ring
    rw [hmul]
    unfold infSum
    simp only [PowerSeries.coeff_mk]
  have hV_sq : PowerSeries.coeff d (V_ser ^ 2) =
      ∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1),
        PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (u + v)) *
          qX ^ (2 * u ^ 2 + 3 * u + 1 + (2 * v ^ 2 + 3 * v + 1))) := by
    have hmul : V_ser ^ 2 = infSum (fun u => infSum (fun v =>
        PowerSeries.C ((-1 : ℤ) ^ (u + v)) *
          qX ^ (2 * u ^ 2 + 3 * u + 1 + (2 * v ^ 2 + 3 * v + 1)))) := by
      rw [sq]
      unfold V_ser
      rw [infSum_mul_right _ hV_stable]
      apply infSum_congr
      intro u
      rw [infSum_mul_left _ hV_stable]
      apply infSum_congr
      intro v
      rw [pow_add (-1 : ℤ), map_mul, pow_add qX]; ring
    rw [hmul]
    unfold infSum
    simp only [PowerSeries.coeff_mk]
  have hsym_split : ∀ (F : ℕ → ℕ → ℤ),
      (∀ u v, F u v = F v u) →
      (∀ u v, d < u + v → F u v = 0) →
      (∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), F u v) =
        (∑ m ∈ Finset.range (d + 1), F m m) +
        2 * ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), F (m + k + 1) m := by
    intro F hsym hvan
    have hdiag : (∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), F u v) =
        (∑ u ∈ Finset.range (d + 1), F u u) +
        (∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), if v < u then F u v else 0) +
        (∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), if u < v then F u v else 0) := by
      have hpoint : ∀ u ∈ Finset.range (d + 1),
          (∑ v ∈ Finset.range (d + 1), F u v) =
            F u u + (∑ v ∈ Finset.range (d + 1), if v < u then F u v else 0) +
            (∑ v ∈ Finset.range (d + 1), if u < v then F u v else 0) := by
        intro u hu
        have htri : ∀ v ∈ Finset.range (d + 1),
            F u v = (if v = u then F u v else 0) + (if v < u then F u v else 0) +
              (if u < v then F u v else 0) := by
          intro v _
          rcases lt_trichotomy v u with hlt | heq | hgt
          · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [heq]
          · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
        rw [Finset.sum_congr rfl htri, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [hu]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hswap : (∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), if u < v then F u v else 0) =
        ∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), if v < u then F u v else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> simp [hsym]
    have hlt_eq : (∑ u ∈ Finset.range (d + 1), ∑ v ∈ Finset.range (d + 1), if v < u then F u v else 0) =
        ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1), F (m + k + 1) m := by
      rw [Finset.sum_comm]
      have h1 : ∀ m ∈ Finset.range (d + 1),
          (∑ u ∈ Finset.range (d + 1), if m < u then F u m else 0) =
            ∑ k ∈ Finset.range (d + 1), F (m + k + 1) m := by
        intro m hm
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsplit : d + 1 = (m + 1) + (d - m) := by omega
        rw [hsplit, Finset.sum_range_add]
        have hz1 : ∑ u ∈ Finset.range (m + 1), (if m < u then F u m else 0) = 0 := by
          apply Finset.sum_eq_zero; intro u hu
          have : ¬ (m < u) := by simp only [Finset.mem_range] at hu; omega
          simp [this]
        rw [hz1, zero_add]
        have heq1 : (∑ k ∈ Finset.range (d - m), if m < m + 1 + k then F (m + 1 + k) m else 0) =
            ∑ k ∈ Finset.range (d - m), F (m + k + 1) m := by
          apply Finset.sum_congr rfl; intro k _
          have hlt : m < m + 1 + k := by omega
          simp only [hlt, ↓reduceIte]
          have : m + 1 + k = m + k + 1 := by omega
          rw [this]
        rw [heq1]
        apply Finset.sum_subset (Finset.range_mono (by omega : d - m ≤ m + 1 + (d - m)))
        intro k _ hk
        have hge : d - m ≤ k := by simp only [Finset.mem_range] at hk; omega
        exact hvan (m + k + 1) m (by omega)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hdiag, hswap, hlt_eq]
    ring
  rw [hU_sq, hV_sq]
  rw [hsym_split (fun u v => PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (u + v)) *
        qX ^ (2 * u ^ 2 + u + (2 * v ^ 2 + v))))
      (fun u v => by rw [add_comm u v, add_comm (2 * u ^ 2 + u)])
      (fun u v h => by
        rw [PowerSeries.coeff_C_mul]
        have hne : d ≠ 2 * u ^ 2 + u + (2 * v ^ 2 + v) := by nlinarith
        simp [qX, PowerSeries.coeff_X_pow, hne])]
  rw [hsym_split (fun u v => PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (u + v)) *
        qX ^ (2 * u ^ 2 + 3 * u + 1 + (2 * v ^ 2 + 3 * v + 1))))
      (fun u v => by rw [add_comm u v, add_comm (2 * u ^ 2 + 3 * u + 1)])
      (fun u v h => by
        rw [PowerSeries.coeff_C_mul]
        have hne : d ≠ 2 * u ^ 2 + 3 * u + 1 + (2 * v ^ 2 + 3 * v + 1) := by nlinarith
        simp [qX, PowerSeries.coeff_X_pow, hne])]
  have heven_odd_sum : ∀ (g : ℕ → ℤ),
      (∀ j, d < j → g j = 0) →
      (∑ j ∈ Finset.range (d + 1), g j) =
        (∑ m ∈ Finset.range (d + 1), g (2 * m)) +
        (∑ m ∈ Finset.range (d + 1), g (2 * m + 1)) := by
    intro g hg
    have h2 : ∑ j ∈ Finset.range (2 * (d + 1)), g j = ∑ j ∈ Finset.range (d + 1), g j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hjd
      exact hg j (by simp only [Finset.mem_range] at hjd; omega)
    rw [← h2]
    have haux : ∀ M : ℕ, ∑ j ∈ Finset.range (2 * M), g j =
        (∑ m ∈ Finset.range M, g (2 * m)) + (∑ m ∈ Finset.range M, g (2 * m + 1)) := by
      intro M
      induction M with
      | zero => simp
      | succ N ih =>
        have h2N : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
        rw [h2N, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    exact haux (d + 1)
  have hdiag_match :
      PowerSeries.coeff d (infSum (fun j => qX ^ (j * (j + 1)))) =
        (∑ m ∈ Finset.range (d + 1),
          PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (m + m)) *
            qX ^ (2 * m ^ 2 + m + (2 * m ^ 2 + m)))) +
        (∑ m ∈ Finset.range (d + 1),
          PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (m + m)) *
            qX ^ (2 * m ^ 2 + 3 * m + 1 + (2 * m ^ 2 + 3 * m + 1)))) := by
    unfold infSum
    rw [PowerSeries.coeff_mk]
    rw [heven_odd_sum (fun j => PowerSeries.coeff d (qX ^ (j * (j + 1))))
      (fun j hj => by
        have hne : d ≠ j * (j + 1) := by nlinarith
        simp [qX, PowerSeries.coeff_X_pow, hne])]
    congr 1
    · apply Finset.sum_congr rfl; intro m _
      have he : 2 * m * (2 * m + 1) = 2 * m ^ 2 + m + (2 * m ^ 2 + m) := by ring
      have hs : (-1 : ℤ) ^ (m + m) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hs, map_one, one_mul, he]
    · apply Finset.sum_congr rfl; intro m _
      have he : (2 * m + 1) * (2 * m + 1 + 1) =
          2 * m ^ 2 + 3 * m + 1 + (2 * m ^ 2 + 3 * m + 1) := by ring
      have hs : (-1 : ℤ) ^ (m + m) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hs, map_one, one_mul, he]
  have hoff_match :
      PowerSeries.coeff d (infSum (fun k => infSum (fun t =>
        2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
          qX ^ ((k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1))))) =
        2 * (∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
          PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (m + k + 1 + m)) *
            qX ^ (2 * (m + k + 1) ^ 2 + (m + k + 1) + (2 * m ^ 2 + m)))) +
        2 * (∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
          PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ (m + k + 1 + m)) *
            qX ^ (2 * (m + k + 1) ^ 2 + 3 * (m + k + 1) + 1 + (2 * m ^ 2 + 3 * m + 1)))) := by
    unfold infSum
    simp only [PowerSeries.coeff_mk]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [heven_odd_sum (fun t =>
        PowerSeries.coeff d (2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
          qX ^ ((k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1))))
      (fun t ht => by
        have hne : d ≠ (k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1) := by nlinarith
        have : 2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
            qX ^ ((k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1)) =
            PowerSeries.C (2 * (-1 : ℤ) ^ (k + 1)) *
              qX ^ ((k + 1) ^ 2 + (k + 1 + t) * (k + 1 + t + 1)) := by
          rw [map_mul]; rfl
        rw [this, PowerSeries.coeff_C_mul]
        simp [qX, PowerSeries.coeff_X_pow, hne])]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro m _
      have he : (k + 1) ^ 2 + (k + 1 + 2 * m) * (k + 1 + 2 * m + 1) =
          2 * (m + k + 1) ^ 2 + (m + k + 1) + (2 * m ^ 2 + m) := by ring
      have hs : (-1 : ℤ) ^ (m + k + 1 + m) = (-1 : ℤ) ^ (k + 1) := by
        have : m + k + 1 + m = 2 * m + (k + 1) := by ring
        rw [this, pow_add, pow_mul]; norm_num
      have h2 : 2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
          qX ^ (2 * (m + k + 1) ^ 2 + (m + k + 1) + (2 * m ^ 2 + m)) =
          PowerSeries.C 2 * (PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
            qX ^ (2 * (m + k + 1) ^ 2 + (m + k + 1) + (2 * m ^ 2 + m))) := by
        change (PowerSeries.C (2 : ℤ) * PowerSeries.C ((-1 : ℤ) ^ (k + 1))) * _ = _
        rw [mul_assoc]
      rw [he, hs, h2, PowerSeries.coeff_C_mul]
    · apply Finset.sum_congr rfl; intro m _
      have he : (k + 1) ^ 2 + (k + 1 + (2 * m + 1)) * (k + 1 + (2 * m + 1) + 1) =
          2 * (m + k + 1) ^ 2 + 3 * (m + k + 1) + 1 + (2 * m ^ 2 + 3 * m + 1) := by ring
      have hs : (-1 : ℤ) ^ (m + k + 1 + m) = (-1 : ℤ) ^ (k + 1) := by
        have : m + k + 1 + m = 2 * m + (k + 1) := by ring
        rw [this, pow_add, pow_mul]; norm_num
      have h2 : 2 * PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
          qX ^ (2 * (m + k + 1) ^ 2 + 3 * (m + k + 1) + 1 + (2 * m ^ 2 + 3 * m + 1)) =
          PowerSeries.C 2 * (PowerSeries.C ((-1 : ℤ) ^ (k + 1)) *
            qX ^ (2 * (m + k + 1) ^ 2 + 3 * (m + k + 1) + 1 + (2 * m ^ 2 + 3 * m + 1))) := by
        change (PowerSeries.C (2 : ℤ) * PowerSeries.C ((-1 : ℤ) ^ (k + 1))) * _ = _
        rw [mul_assoc]
      rw [he, hs, h2, PowerSeries.coeff_C_mul]
  rw [hdiag_match, hoff_match]
  ring

/-- Inner sum for `C_1(q)`: `(-1)^{T(j)} q^{T(j)} + 2 * sum_{u=0}^{j-1} (-1)^{T(u)} q^{T(u)}`. -/
noncomputable def C1_inner (j : ℕ) : PS :=
  PowerSeries.C (triSign j) * qX ^ (j * (j + 1) / 2) +
    2 * ∑ u ∈ Finset.range j, PowerSeries.C (triSign u) * qX ^ (u * (u + 1) / 2)

/-- Exact evaluation `C_1(q) = sum_{j >= 0} q^{j(j+1)} * C1_inner j`. -/
theorem C1_eq_sum :
    C1_ser = infSum (fun j => qX ^ (j * (j + 1)) * C1_inner j) := by
  let w : ℕ → PS := fun m =>
    qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) * invQPochMon 1 2 2 (2 * m)
  have hC1_w : ∀ m : ℕ,
      qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1) =
        w m * qPoch (-qX) 2 m := by
    intro m
    dsimp only [w]
    have h0 : PowerSeries.coeff 0 (qPoch (-(qX ^ 2)) 2 m * qPoch (qX ^ 2) 2 (2 * m)) = 1 := by
      have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
      have hn2 : PowerSeries.coeff 0 (-(qX ^ 2)) = 0 := by rw [map_neg, h2, neg_zero]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_zero_qPoch _ _ _ hn2, coeff_zero_qPoch _ _ _ h2, one_mul]
    apply mul_left_cancel_unit h0
    have hinv1 : qPoch (-(qX ^ 2)) 2 m * invQPochMon (-1) 2 2 m = 1 := by
      have h := qPoch_mul_invQPochMon (-1) 2 2 m (by omega)
      have hrew : PowerSeries.C (-1 : ℤ) * qX ^ 2 = -(qX ^ 2) := by
        rw [map_neg, map_one, neg_mul, one_mul]
      rwa [hrew] at h
    have hinv2 : qPoch (qX ^ 2) 2 (2 * m) * invQPochMon 1 2 2 (2 * m) = 1 := by
      have h := qPoch_mul_invQPochMon 1 2 2 (2 * m) (by omega)
      rwa [map_one, one_mul] at h
    calc
      qPoch (-(qX ^ 2)) 2 m * qPoch (qX ^ 2) 2 (2 * m) *
          (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1))
          = qX ^ m * geom (-1) (2 * m + 1) * qPoch (qX ^ 2) 2 (2 * m) *
            (qPoch (-(qX ^ 2)) 2 m * invQPochMon (-1) 2 2 m) := by ring
      _ = qX ^ m * geom (-1) (2 * m + 1) *
            ((qPoch qX 2 m * qPoch (-qX) 2 m) * (qPoch (qX ^ 2) 2 m * qPoch (-(qX ^ 2)) 2 m)) := by
            rw [hinv1, mul_one, qPoch_two_even_split, qPoch_four_split, qPoch_two_four_split]
      _ = qX ^ m * (qPoch qX 2 m * qPoch (qX ^ 2) 2 m) * geom (-1) (2 * m + 1) *
            qPoch (-qX) 2 m * qPoch (-(qX ^ 2)) 2 m *
            (qPoch (qX ^ 2) 2 (2 * m) * invQPochMon 1 2 2 (2 * m)) := by
            rw [hinv2, mul_one]; ring
      _ = qPoch (-(qX ^ 2)) 2 m * qPoch (qX ^ 2) 2 (2 * m) *
            (qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) *
              invQPochMon 1 2 2 (2 * m) * qPoch (-qX) 2 m) := by
            rw [← qPoch_one_even_split]; ring
  let pairTerm : ℕ → PS := fun k =>
    PowerSeries.C (triSign ((k + 1 : ℕ) : ℤ)) * qX ^ (pentExp ((k + 1 : ℕ) : ℤ)) +
    PowerSeries.C (triSign (-((k + 1 : ℕ) : ℤ))) * qX ^ (pentExp (-((k + 1 : ℕ) : ℤ)))
  have hbp2_sym : ∀ m : ℕ,
      qPoch (-qX) 2 m =
        qBinom 2 (2 * m) m +
        ∑ k ∈ Finset.range m, pairTerm k * qBinom 2 (2 * m) (m + (k + 1)) := by
    intro m
    rw [← bailey_pair_2 m]
    have hbij : ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        PowerSeries.C (triSign r) * qX ^ (pentExp r) * qBinomZ 2 (2 * m) ((m : ℤ) + r) =
        ∑ i ∈ Finset.range (2 * m + 1),
          PowerSeries.C (triSign ((i : ℤ) - m)) * qX ^ (pentExp ((i : ℤ) - m)) *
            qBinom 2 (2 * m) i := by
      apply Finset.sum_nbij (fun r => ((m : ℤ) + r).toNat)
      · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2; dsimp only at h; omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        refine ⟨(i : ℤ) - m, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        have h1 : ((((m : ℤ) + r).toNat : ℤ) - m) = r := by omega
        rw [h1]
        unfold qBinomZ
        have hge : 0 ≤ (m : ℤ) + r := by omega
        simp only [hge, ↓reduceIte]
    rw [hbij, sum_range_two_mul_add_one m]
    congr 1
    · simp [triSign, pentExp]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk1 : k + 1 ≤ m := Finset.mem_range.mp hk
      have h1 : (((m + (k + 1) : ℕ) : ℤ) - m) = ((k + 1 : ℕ) : ℤ) := by omega
      have h2 : (((m - (k + 1) : ℕ) : ℤ) - m) = -((k + 1 : ℕ) : ℤ) := by omega
      have hsym : qBinom 2 (2 * m) (m - (k + 1)) = qBinom 2 (2 * m) (m + (k + 1)) := by
        have h := qBinom_symm (step := 2) (by omega) (n := 2 * m) (k := m + (k + 1)) (by omega)
        have hsub : 2 * m - (m + (k + 1)) = m - (k + 1) := by omega
        rwa [hsub] at h
      rw [h1, h2, hsym]
      dsimp only [pairTerm]; ring
  have hC1_S : C1_ser = S_ser 0 + infSum (fun k => pairTerm k * S_ser (k + 1)) := by
    let term : ℕ → ℕ → PS := fun m k =>
      if k < m then w m * (pairTerm k * qBinom 2 (2 * m) (m + (k + 1))) else 0
    have hsplit : C1_ser =
        infSum (fun m => w m * qBinom 2 (2 * m) m) +
        infSum (fun m => infSum (fun k => term m k)) := by
      rw [← infSum_add]
      unfold C1_ser
      apply infSum_congr
      intro m
      rw [hC1_w m, hbp2_sym m, mul_add, Finset.mul_sum]
      congr 1
      apply PowerSeries.ext; intro d
      unfold infSum
      rw [PowerSeries.coeff_mk, map_sum]
      have hcut : ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff d (term m k) =
          ∑ k ∈ Finset.range m, PowerSeries.coeff d (term m k) := by
        by_cases hmd : m ≤ d + 1
        · symm
          apply Finset.sum_subset (Finset.range_mono hmd)
          intro k _ hkm
          have hnot : ¬ (k < m) := by simp only [Finset.mem_range] at hkm; omega
          simp [term, hnot]
        · apply Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ m))
          intro k hk hkd
          have hlt : k < m := Finset.mem_range.mp hk
          have hgt : d < k := by simp only [Finset.mem_range] at hkd; omega
          dsimp only [term]
          simp only [hlt, ↓reduceIte]
          have : w m * (pairTerm k * qBinom 2 (2 * m) (m + (k + 1))) =
              qX ^ m * (qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) * invQPochMon 1 2 2 (2 * m) *
                (pairTerm k * qBinom 2 (2 * m) (m + (k + 1)))) := by dsimp only [w]; ring
          rw [this]
          exact coeff_X_pow_mul_zero _ (by omega)
      rw [hcut]
      apply Finset.sum_congr rfl
      intro k hk
      simp [term, Finset.mem_range.mp hk]
    have hS0 : infSum (fun m => w m * qBinom 2 (2 * m) m) = S_ser 0 := by
      unfold S_ser
      apply infSum_congr; intro m
      dsimp only [w]
      have hqb := qBinom_mul_invQPochMon_two (n := 2 * m) (k := m) (by omega)
      have h2mm : 2 * m - m = m := by omega
      rw [h2mm] at hqb
      simp only [zero_add, mul_zero]
      calc
        qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) * invQPochMon 1 2 2 (2 * m) *
            qBinom 2 (2 * m) m
            = qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) *
              (qBinom 2 (2 * m) m * invQPochMon 1 2 2 (2 * m)) := by ring
        _ = qX ^ m * qPoch qX 1 (2 * m) * geom (-1) (2 * m + 1) *
              invQPochMon 1 2 2 m * invQPochMon 1 2 2 m := by rw [hqb]; ring
    rw [hsplit, hS0, infSum_swap]
    congr 1
    apply infSum_congr; intro k
    have hst_Sk : SumStable (fun n =>
        qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
          invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * (k + 1) + n)) := by
      intro n d hdn; dsimp only
      rw [mul_assoc (qX ^ (k + 1 + n)), mul_assoc (qX ^ (k + 1 + n)), mul_assoc (qX ^ (k + 1 + n))]
      exact coeff_X_pow_mul_zero _ (by omega)
    unfold S_ser
    rw [infSum_mul_left _ hst_Sk]
    apply PowerSeries.ext; intro d
    unfold infSum
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hshift : ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (term m k) =
        ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (term (k + 1 + n) k) := by
      by_cases hkd : k + 1 ≤ d + 1
      · have hsplit2 : d + 1 = (k + 1) + (d - k) := by omega
        rw [hsplit2, Finset.sum_range_add]
        have hzero : ∑ m ∈ Finset.range (k + 1), PowerSeries.coeff d (term m k) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          have hnot : ¬ (k < m) := by simp only [Finset.mem_range] at hm; omega
          simp [term, hnot]
        rw [hzero, zero_add]
        apply Finset.sum_subset (Finset.range_mono (by omega : d - k ≤ k + 1 + (d - k)))
        intro n _ hnd
        have hge : d - k ≤ n := by simp only [Finset.mem_range] at hnd; omega
        have hlt : k < k + 1 + n := by omega
        dsimp only [term]
        simp only [hlt, ↓reduceIte]
        have : w (k + 1 + n) * (pairTerm k * qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1))) =
            qX ^ (k + 1 + n) * (qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
              invQPochMon 1 2 2 (2 * (k + 1 + n)) *
              (pairTerm k * qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1)))) := by
          dsimp only [w]; ring
        rw [this]
        exact coeff_X_pow_mul_zero _ (by omega)
      · have hL0 : ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (term m k) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          have hnot : ¬ (k < m) := by simp only [Finset.mem_range] at hm; omega
          simp [term, hnot]
        have hR0 : ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (term (k + 1 + n) k) = 0 := by
          apply Finset.sum_eq_zero; intro n _
          have hlt : k < k + 1 + n := by omega
          dsimp only [term]
          simp only [hlt, ↓reduceIte]
          have : w (k + 1 + n) * (pairTerm k * qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1))) =
              qX ^ (k + 1 + n) * (qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
                invQPochMon 1 2 2 (2 * (k + 1 + n)) *
                (pairTerm k * qBinom 2 (2 * (k + 1 + n)) (k + 1 + n + (k + 1)))) := by
            dsimp only [w]; ring
          rw [this]
          exact coeff_X_pow_mul_zero _ (by omega)
        rw [hL0, hR0]
    rw [hshift]
    apply Finset.sum_congr rfl; intro n _
    congr 1
    have hlt : k < k + 1 + n := by omega
    dsimp only [term, w]
    simp only [hlt, ↓reduceIte]
    have hidx1 : k + 1 + n + (k + 1) = 2 * (k + 1) + n := by ring
    have hidx2 : 2 * (k + 1 + n) - (2 * (k + 1) + n) = n := by omega
    have hqb := qBinom_mul_invQPochMon_two (n := 2 * (k + 1 + n)) (k := 2 * (k + 1) + n) (by omega)
    rw [hidx2] at hqb
    rw [hidx1]
    calc
      qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
          invQPochMon 1 2 2 (2 * (k + 1 + n)) *
          (pairTerm k * qBinom 2 (2 * (k + 1 + n)) (2 * (k + 1) + n))
          = pairTerm k * (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) *
              geom (-1) (2 * (k + 1 + n) + 1) *
              (qBinom 2 (2 * (k + 1 + n)) (2 * (k + 1) + n) *
                invQPochMon 1 2 2 (2 * (k + 1 + n)))) := by ring
      _ = pairTerm k * (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) *
              geom (-1) (2 * (k + 1 + n) + 1) *
              invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * (k + 1) + n)) := by
            rw [hqb]; ring
  have hpair_eval : ∀ k : ℕ,
      pairTerm k * S_ser (k + 1) =
        (PowerSeries.C (triSign ((k + 1 : ℕ) : ℤ)) * qX ^ ((k + 1) * (k + 2) / 2) +
         PowerSeries.C (triSign (k : ℤ)) * qX ^ (k * (k + 1) / 2)) *
          infSum (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by
    intro k
    have hp1 : pentExp ((k + 1 : ℕ) : ℤ) = (k + 1) ^ 2 + (k + 1) * (k + 2) / 2 := by
      unfold pentExp
      rcases two_dvd_mul_pred (k + 2) with ⟨a, ha⟩
      have hk2 : k + 2 - 1 = k + 1 := by omega
      rw [hk2] at ha
      have hdiv : (k + 1) * (k + 2) / 2 = a := by
        rw [mul_comm, ha, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      have hnum : ((k + 1 : ℕ) : ℤ) * (3 * ((k + 1 : ℕ) : ℤ) + 1) =
          2 * (((k + 1) ^ 2 + a : ℕ) : ℤ) := by
        have ha' : (((k + 2) * (k + 1) : ℕ) : ℤ) = 2 * (a : ℤ) := by exact_mod_cast ha
        push_cast at ha' ⊢; linarith
      rw [hnum, Int.mul_ediv_cancel_left _ (by omega), Int.toNat_natCast]
    have hp2 : pentExp (-((k + 1 : ℕ) : ℤ)) = (k + 1) ^ 2 + k * (k + 1) / 2 := by
      unfold pentExp
      rcases two_dvd_mul_pred (k + 1) with ⟨a, ha⟩
      rw [Nat.add_sub_cancel] at ha
      have hdiv : k * (k + 1) / 2 = a := by
        rw [mul_comm, ha, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      have hnum : (-((k + 1 : ℕ) : ℤ)) * (3 * (-((k + 1 : ℕ) : ℤ)) + 1) =
          2 * (((k + 1) ^ 2 + a : ℕ) : ℤ) := by
        have ha' : (((k + 1) * k : ℕ) : ℤ) = 2 * (a : ℤ) := by exact_mod_cast ha
        push_cast at ha' ⊢; linarith
      rw [hnum, Int.mul_ediv_cancel_left _ (by omega), Int.toNat_natCast]
    have hs2 : triSign (-((k + 1 : ℕ) : ℤ)) = triSign (k : ℤ) := by
      have h : -((k + 1 : ℕ) : ℤ) = -1 - (k : ℤ) := by omega
      rw [h, triSign_neg_sub_one]
    dsimp only [pairTerm]
    rw [hp1, hp2, hs2, pow_add, pow_add]
    calc
      (PowerSeries.C (triSign ((k + 1 : ℕ) : ℤ)) *
          (qX ^ ((k + 1) ^ 2) * qX ^ ((k + 1) * (k + 2) / 2)) +
        PowerSeries.C (triSign (k : ℤ)) * (qX ^ ((k + 1) ^ 2) * qX ^ (k * (k + 1) / 2))) *
          S_ser (k + 1)
          = (PowerSeries.C (triSign ((k + 1 : ℕ) : ℤ)) * qX ^ ((k + 1) * (k + 2) / 2) +
              PowerSeries.C (triSign (k : ℤ)) * qX ^ (k * (k + 1) / 2)) *
            (qX ^ ((k + 1) ^ 2) * S_ser (k + 1)) := by ring
      _ = (PowerSeries.C (triSign ((k + 1 : ℕ) : ℤ)) * qX ^ ((k + 1) * (k + 2) / 2) +
              PowerSeries.C (triSign (k : ℤ)) * qX ^ (k * (k + 1) / 2)) *
            infSum (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by rw [S_ser_eval]
  rw [hC1_S]
  have hS0 : S_ser 0 = infSum (fun j => qX ^ (j * (j + 1))) := by
    have h := S_ser_eval 0
    simpa using h
  rw [hS0, infSum_congr hpair_eval]
  let a : ℕ → PS := fun k =>
    PowerSeries.C (triSign ((k + 1 : ℕ) : ℤ)) * qX ^ ((k + 1) * (k + 2) / 2) +
    PowerSeries.C (triSign (k : ℤ)) * qX ^ (k * (k + 1) / 2)
  have hinner_eq : ∀ j : ℕ, C1_inner j = 1 + ∑ k ∈ Finset.range j, a k := by
    intro j
    induction j with
    | zero => simp [C1_inner, triSign]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      unfold C1_inner
      rw [Finset.sum_range_succ]
      dsimp only [a]
      ring
  apply PowerSeries.ext; intro d
  rw [map_add]
  have hst_t : ∀ k : ℕ, SumStable (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by
    intro k t r hr
    have hne : r ≠ (k + 1 + t) * (k + 1 + t + 1) := by nlinarith
    simp [qX, PowerSeries.coeff_X_pow, hne]
  have hR_sum : PowerSeries.coeff d (infSum (fun j => qX ^ (j * (j + 1)) * C1_inner j)) =
      PowerSeries.coeff d (infSum (fun j => qX ^ (j * (j + 1)))) +
      ∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range j,
        PowerSeries.coeff d (a k * qX ^ (j * (j + 1))) := by
    unfold infSum
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hpt : ∀ j ∈ Finset.range (d + 1),
        PowerSeries.coeff d (qX ^ (j * (j + 1)) * C1_inner j) =
          PowerSeries.coeff d (qX ^ (j * (j + 1))) +
          ∑ k ∈ Finset.range j, PowerSeries.coeff d (a k * qX ^ (j * (j + 1))) := by
      intro j _
      rw [hinner_eq j, mul_add, mul_one, map_add, Finset.mul_sum, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro k _
      rw [mul_comm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  rw [hR_sum]
  congr 1
  have hL_sum : PowerSeries.coeff d
      (infSum (fun k => a k * infSum (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1))))) =
      ∑ k ∈ Finset.range (d + 1), ∑ t ∈ Finset.range (d + 1),
        PowerSeries.coeff d (a k * qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by
    have hpush : infSum (fun k => a k * infSum (fun t => qX ^ ((k + 1 + t) * (k + 1 + t + 1)))) =
        infSum (fun k => infSum (fun t => a k * qX ^ ((k + 1 + t) * (k + 1 + t + 1)))) := by
      apply infSum_congr; intro k
      exact infSum_mul_left (a k) (hst_t k)
    rw [hpush]
    unfold infSum
    simp only [PowerSeries.coeff_mk]
  rw [hL_sum]
  have htri_sum : (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range j,
      PowerSeries.coeff d (a k * qX ^ (j * (j + 1)))) =
      ∑ k ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if k < j then PowerSeries.coeff d (a k * qX ^ (j * (j + 1))) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : ∑ k ∈ Finset.range j, PowerSeries.coeff d (a k * qX ^ (j * (j + 1))) =
        ∑ k ∈ Finset.range (d + 1),
          if k < j then PowerSeries.coeff d (a k * qX ^ (j * (j + 1))) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.range (d + 1)).filter (fun k => k < j) = Finset.range j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    exact hsub
  rw [htri_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsplit2 : d + 1 = (k + 1) + (d - k) := by omega
  conv_rhs => rw [hsplit2, Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range (k + 1),
      (if k < j then PowerSeries.coeff d (a k * qX ^ (j * (j + 1))) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have : ¬ (k < j) := by simp only [Finset.mem_range] at hj; omega
    simp [this]
  rw [hz, zero_add]
  have hr : ∑ t ∈ Finset.range (d - k),
      (if k < k + 1 + t then PowerSeries.coeff d (a k * qX ^ ((k + 1 + t) * (k + 1 + t + 1))) else 0) =
      ∑ t ∈ Finset.range (d - k),
        PowerSeries.coeff d (a k * qX ^ ((k + 1 + t) * (k + 1 + t + 1))) := by
    apply Finset.sum_congr rfl; intro t _
    have hlt : k < k + 1 + t := by omega
    simp only [hlt, ↓reduceIte]
  rw [hr]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : d - k ≤ d + 1))
  intro t _ htd
  have hge : d - k ≤ t := by simp only [Finset.mem_range] at htd; omega
  have hlt : d < (k + 1 + t) * (k + 1 + t + 1) := by nlinarith
  exact coeff_mul_X_pow_zero (a k) hlt

/-- Exact identity `U_ser - V_ser = K_ser`. -/
theorem U_sub_V_eq_K : U_ser - V_ser = K_ser := by
  have hU_st : SumStable (fun u => PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + u)) := by
    intro u d hdu
    have hne : d ≠ 2 * u ^ 2 + u := by nlinarith
    rw [PowerSeries.coeff_C_mul]; simp [qX, PowerSeries.coeff_X_pow, hne]
  unfold U_ser V_ser K_ser
  rw [infSum_cons hU_st]
  have hz : PowerSeries.C ((-1 : ℤ) ^ 0) * qX ^ (2 * 0 ^ 2 + 0) = 1 := by simp
  rw [hz, add_sub_assoc, ← infSum_sub]
  congr 1
  apply infSum_congr
  intro j
  have h1 : 2 * (j + 1) ^ 2 - (j + 1) = 2 * j ^ 2 + 3 * j + 1 := by
    have : 2 * (j + 1) ^ 2 = (2 * j ^ 2 + 3 * j + 1) + (j + 1) := by ring
    omega
  have hsign : PowerSeries.C ((-1 : ℤ) ^ (j + 1)) = - PowerSeries.C ((-1 : ℤ) ^ j) := by
    rw [pow_succ, mul_neg_one, map_neg]
  rw [h1, hsign]
  ring

/-- Indicator predicate for the `{0, 1}` coefficients of `J(q) = (U(q) + V(q)) / (1 - q^2)`. -/
def J_pred (n : ℕ) : Bool :=
  if n % 2 = 0 then
    let t := n / 2
    (List.range (t + 1)).any (fun m => decide (4 * m ^ 2 + m ≤ t ∧ t ≤ 4 * m ^ 2 + 7 * m + 2))
  else
    let t := n / 2
    (List.range (t + 1)).any (fun m => decide (4 * m ^ 2 + 3 * m ≤ t ∧ t ≤ 4 * m ^ 2 + 5 * m))

/-- Explicit `{0, 1}`-coefficient formal power series `J(q)`. -/
noncomputable def J_ser : PS :=
  PowerSeries.mk (fun n => if J_pred n then 1 else 0)

lemma coeff_J_zero : PowerSeries.coeff 0 J_ser = 1 := by
  unfold J_ser
  rw [PowerSeries.coeff_mk]
  have : J_pred 0 = true := by decide
  rw [this]; rfl

lemma coeff_J_nonneg (n : ℕ) : 0 ≤ PowerSeries.coeff n J_ser := by
  unfold J_ser
  rw [PowerSeries.coeff_mk]
  split_ifs <;> omega

lemma coeff_J_le_one (n : ℕ) : PowerSeries.coeff n J_ser ≤ 1 := by
  unfold J_ser
  rw [PowerSeries.coeff_mk]
  split_ifs <;> omega

lemma J_pred_even_iff (t : ℕ) :
    J_pred (2 * t) = true ↔ ∃ m : ℕ, 4 * m ^ 2 + m ≤ t ∧ t ≤ 4 * m ^ 2 + 7 * m + 2 := by
  unfold J_pred
  have hmod : (2 * t) % 2 = 0 := by omega
  have hdiv : (2 * t) / 2 = t := by omega
  simp only [hmod, hdiv, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩
  · rintro ⟨m, hm1, hm2⟩; exact ⟨m, by nlinarith, hm1, hm2⟩

lemma J_pred_odd_iff (t : ℕ) :
    J_pred (2 * t + 1) = true ↔ ∃ m : ℕ, 4 * m ^ 2 + 3 * m ≤ t ∧ t ≤ 4 * m ^ 2 + 5 * m := by
  unfold J_pred
  have hmod : ¬ ((2 * t + 1) % 2 = 0) := by omega
  have hdiv : (2 * t + 1) / 2 = t := by omega
  simp only [hmod, hdiv, ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩
  · rintro ⟨m, hm1, hm2⟩; exact ⟨m, by nlinarith, hm1, hm2⟩

lemma even_interval_unique {t m1 m2 : ℕ}
    (ha1 : 4 * m1 ^ 2 + m1 ≤ t + 1) (hb1 : t + 1 ≤ 4 * m1 ^ 2 + 7 * m1 + 2)
    (ha2 : 4 * m2 ^ 2 + m2 ≤ t) (hb2 : t ≤ 4 * m2 ^ 2 + 7 * m2 + 2) : m1 = m2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : m1 + 1 ≤ m2 := hlt
    have hstep : 4 * m1 ^ 2 + 7 * m1 + 2 < 4 * (m1 + 1) ^ 2 + (m1 + 1) := by nlinarith
    have hmono : 4 * (m1 + 1) ^ 2 + (m1 + 1) ≤ 4 * m2 ^ 2 + m2 := by nlinarith
    omega
  · have hle : m2 + 1 ≤ m1 := hgt
    have hstep : 4 * m2 ^ 2 + 7 * m2 + 3 < 4 * (m2 + 1) ^ 2 + (m2 + 1) := by nlinarith
    have hmono : 4 * (m2 + 1) ^ 2 + (m2 + 1) ≤ 4 * m1 ^ 2 + m1 := by nlinarith
    omega

lemma odd_interval_unique {t m1 m2 : ℕ}
    (ha1 : 4 * m1 ^ 2 + 3 * m1 ≤ t + 1) (hb1 : t + 1 ≤ 4 * m1 ^ 2 + 5 * m1)
    (ha2 : 4 * m2 ^ 2 + 3 * m2 ≤ t) (hb2 : t ≤ 4 * m2 ^ 2 + 5 * m2) : m1 = m2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : m1 + 1 ≤ m2 := hlt
    have hstep : 4 * m1 ^ 2 + 5 * m1 < 4 * (m1 + 1) ^ 2 + 3 * (m1 + 1) := by nlinarith
    have hmono : 4 * (m1 + 1) ^ 2 + 3 * (m1 + 1) ≤ 4 * m2 ^ 2 + 3 * m2 := by nlinarith
    omega
  · have hle : m2 + 1 ≤ m1 := hgt
    have hstep : 4 * m2 ^ 2 + 5 * m2 + 1 < 4 * (m2 + 1) ^ 2 + 3 * (m2 + 1) := by nlinarith
    have hmono : 4 * (m2 + 1) ^ 2 + 3 * (m2 + 1) ≤ 4 * m1 ^ 2 + 3 * m1 := by nlinarith
    omega

lemma coeff_U_ser (d : ℕ) :
    PowerSeries.coeff d U_ser =
      (by classical exact if ∃ m : ℕ, d = 8 * m ^ 2 + 2 * m then (1 : ℤ) else 0) -
      (by classical exact if ∃ m : ℕ, d = 8 * m ^ 2 + 10 * m + 3 then (1 : ℤ) else 0) := by
  classical
  unfold U_ser infSum
  rw [PowerSeries.coeff_mk]
  have hpt : ∀ u : ℕ,
      PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + u)) =
        if d = 2 * u ^ 2 + u then (-1 : ℤ) ^ u else 0 := by
    intro u
    rw [PowerSeries.coeff_C_mul]
    simp only [qX, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun u _ => hpt u)]
  have hinj : ∀ u1 u2 : ℕ, 2 * u1 ^ 2 + u1 = 2 * u2 ^ 2 + u2 → u1 = u2 := by
    intro u1 u2 h; nlinarith
  by_cases hex : ∃ u : ℕ, d = 2 * u ^ 2 + u
  · rcases hex with ⟨u, hu⟩
    have hu_mem : u ∈ Finset.range (d + 1) := by rw [Finset.mem_range]; nlinarith
    have hsum : ∑ i ∈ Finset.range (d + 1), (if d = 2 * i ^ 2 + i then (-1 : ℤ) ^ i else 0) =
        (-1 : ℤ) ^ u := by
      rw [Finset.sum_eq_single u]
      · simp only [hu, ↓reduceIte]
      · intro i _ hiu
        have hne : d ≠ 2 * i ^ 2 + i := fun h => hiu (hinj i u (h.symm.trans hu))
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd hu_mem h
    rw [hsum]
    rcases Nat.even_or_odd u with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : ∃ m' : ℕ, d = 8 * m' ^ 2 + 2 * m' := ⟨m, by rw [hu, hm]; ring⟩
      have h2 : ¬ ∃ m' : ℕ, d = 8 * m' ^ 2 + 10 * m' + 3 := by rintro ⟨m', hm'⟩; omega
      simp only [h1, h2, ↓reduceIte, sub_zero]
      rw [hm, ← two_mul, pow_mul]; norm_num
    · have h1 : ¬ ∃ m' : ℕ, d = 8 * m' ^ 2 + 2 * m' := by rintro ⟨m', hm'⟩; omega
      have h2 : ∃ m' : ℕ, d = 8 * m' ^ 2 + 10 * m' + 3 := ⟨m, by rw [hu, hm]; ring⟩
      simp only [h1, h2, ↓reduceIte, zero_sub]
      rw [hm, pow_succ, pow_mul]; norm_num
  · have hsum : ∑ i ∈ Finset.range (d + 1), (if d = 2 * i ^ 2 + i then (-1 : ℤ) ^ i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hne : d ≠ 2 * i ^ 2 + i := fun h => hex ⟨i, h⟩
      simp only [hne, ↓reduceIte]
    have h1 : ¬ ∃ m : ℕ, d = 8 * m ^ 2 + 2 * m := by rintro ⟨m, hm⟩; exact hex ⟨2 * m, by rw [hm]; ring⟩
    have h2 : ¬ ∃ m : ℕ, d = 8 * m ^ 2 + 10 * m + 3 := by
      rintro ⟨m, hm⟩; exact hex ⟨2 * m + 1, by rw [hm]; ring⟩
    simp only [hsum, h1, h2, ↓reduceIte, sub_self]

lemma coeff_V_ser (d : ℕ) :
    PowerSeries.coeff d V_ser =
      (by classical exact if ∃ m : ℕ, d = 8 * m ^ 2 + 6 * m + 1 then (1 : ℤ) else 0) -
      (by classical exact if ∃ m : ℕ, d = 8 * m ^ 2 + 14 * m + 6 then (1 : ℤ) else 0) := by
  classical
  unfold V_ser infSum
  rw [PowerSeries.coeff_mk]
  have hpt : ∀ u : ℕ,
      PowerSeries.coeff d (PowerSeries.C ((-1 : ℤ) ^ u) * qX ^ (2 * u ^ 2 + 3 * u + 1)) =
        if d = 2 * u ^ 2 + 3 * u + 1 then (-1 : ℤ) ^ u else 0 := by
    intro u
    rw [PowerSeries.coeff_C_mul]
    simp only [qX, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun u _ => hpt u)]
  have hinj : ∀ u1 u2 : ℕ, 2 * u1 ^ 2 + 3 * u1 + 1 = 2 * u2 ^ 2 + 3 * u2 + 1 → u1 = u2 := by
    intro u1 u2 h; nlinarith
  by_cases hex : ∃ u : ℕ, d = 2 * u ^ 2 + 3 * u + 1
  · rcases hex with ⟨u, hu⟩
    have hu_mem : u ∈ Finset.range (d + 1) := by rw [Finset.mem_range]; nlinarith
    have hsum : ∑ i ∈ Finset.range (d + 1),
        (if d = 2 * i ^ 2 + 3 * i + 1 then (-1 : ℤ) ^ i else 0) = (-1 : ℤ) ^ u := by
      rw [Finset.sum_eq_single u]
      · simp only [hu, ↓reduceIte]
      · intro i _ hiu
        have hne : d ≠ 2 * i ^ 2 + 3 * i + 1 := fun h => hiu (hinj i u (h.symm.trans hu))
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd hu_mem h
    rw [hsum]
    rcases Nat.even_or_odd u with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : ∃ m' : ℕ, d = 8 * m' ^ 2 + 6 * m' + 1 := ⟨m, by rw [hu, hm]; ring⟩
      have h2 : ¬ ∃ m' : ℕ, d = 8 * m' ^ 2 + 14 * m' + 6 := by rintro ⟨m', hm'⟩; omega
      simp only [h1, h2, ↓reduceIte, sub_zero]
      rw [hm, ← two_mul, pow_mul]; norm_num
    · have h1 : ¬ ∃ m' : ℕ, d = 8 * m' ^ 2 + 6 * m' + 1 := by rintro ⟨m', hm'⟩; omega
      have h2 : ∃ m' : ℕ, d = 8 * m' ^ 2 + 14 * m' + 6 := ⟨m, by rw [hu, hm]; ring⟩
      simp only [h1, h2, ↓reduceIte, zero_sub]
      rw [hm, pow_succ, pow_mul]; norm_num
  · have hsum : ∑ i ∈ Finset.range (d + 1),
        (if d = 2 * i ^ 2 + 3 * i + 1 then (-1 : ℤ) ^ i else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hne : d ≠ 2 * i ^ 2 + 3 * i + 1 := fun h => hex ⟨i, h⟩
      simp only [hne, ↓reduceIte]
    have h1 : ¬ ∃ m : ℕ, d = 8 * m ^ 2 + 6 * m + 1 := by
      rintro ⟨m, hm⟩; exact hex ⟨2 * m, by rw [hm]; ring⟩
    have h2 : ¬ ∃ m : ℕ, d = 8 * m ^ 2 + 14 * m + 6 := by
      rintro ⟨m, hm⟩; exact hex ⟨2 * m + 1, by rw [hm]; ring⟩
    simp only [hsum, h1, h2, ↓reduceIte, sub_self]

lemma coeff_one_sub_X_sq_mul_J_even (t : ℕ) :
    PowerSeries.coeff (2 * t) ((1 - qX ^ 2) * J_ser) =
      PowerSeries.coeff (2 * t) (U_ser + V_ser) := by
  classical
  rw [sub_mul, one_mul, map_sub, map_add, coeff_U_ser, coeff_V_ser]
  have hno1 : ¬ ∃ m : ℕ, 2 * t = 8 * m ^ 2 + 10 * m + 3 := by rintro ⟨m, hm⟩; omega
  have hno2 : ¬ ∃ m : ℕ, 2 * t = 8 * m ^ 2 + 6 * m + 1 := by rintro ⟨m, hm⟩; omega
  simp only [hno1, hno2, ↓reduceIte, sub_zero, zero_sub]
  cases t with
  | zero =>
    simp only [mul_zero]
    rw [coeff_X_pow_mul_zero J_ser (by omega), coeff_J_zero]
    have h0 : ∃ m : ℕ, 0 = 8 * m ^ 2 + 2 * m := ⟨0, rfl⟩
    have h0' : ¬ ∃ m : ℕ, 0 = 8 * m ^ 2 + 14 * m + 6 := by rintro ⟨m, hm⟩; omega
    simp only [h0, h0', ↓reduceIte]; ring
  | succ t =>
    have hshift : PowerSeries.coeff (2 * (t + 1)) (qX ^ 2 * J_ser) = PowerSeries.coeff (2 * t) J_ser := by
      have : 2 * (t + 1) = 2 * t + 2 := by ring
      rw [this]; simp [qX, PowerSeries.coeff_X_pow_mul]
    rw [hshift]
    unfold J_ser
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have he1 : (∃ m : ℕ, 2 * (t + 1) = 8 * m ^ 2 + 2 * m) ↔ (∃ m : ℕ, t + 1 = 4 * m ^ 2 + m) := by
      constructor <;> (rintro ⟨m, hm⟩; exact ⟨m, by omega⟩)
    have he2 : (∃ m : ℕ, 2 * (t + 1) = 8 * m ^ 2 + 14 * m + 6) ↔ (∃ m : ℕ, t = 4 * m ^ 2 + 7 * m + 2) := by
      constructor <;> (rintro ⟨m, hm⟩; exact ⟨m, by omega⟩)
    cases hcur : J_pred (2 * (t + 1)) <;> cases hprv : J_pred (2 * t)
    · have h1 : ¬ ∃ m, 2 * (t + 1) = 8 * m ^ 2 + 2 * m := by
        intro h; rcases he1.mp h with ⟨m, hm⟩
        have := (J_pred_even_iff (t + 1)).mpr ⟨m, by omega, by omega⟩
        rw [hcur] at this; cases this
      have h2 : ¬ ∃ m, 2 * (t + 1) = 8 * m ^ 2 + 14 * m + 6 := by
        intro h; rcases he2.mp h with ⟨m, hm⟩
        have := (J_pred_even_iff t).mpr ⟨m, by omega, by omega⟩
        rw [hprv] at this; cases this
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; ring
    · rcases (J_pred_even_iff t).mp hprv with ⟨m, hm1, hm2⟩
      have ht_end : t = 4 * m ^ 2 + 7 * m + 2 := by
        by_contra hne
        have := (J_pred_even_iff (t + 1)).mpr ⟨m, by omega, by omega⟩
        rw [hcur] at this; cases this
      have h1 : ¬ ∃ m', 2 * (t + 1) = 8 * m' ^ 2 + 2 * m' := by
        intro h; rcases he1.mp h with ⟨m', hm'⟩
        have := (J_pred_even_iff (t + 1)).mpr ⟨m', by omega, by omega⟩
        rw [hcur] at this; cases this
      have h2 : ∃ m', 2 * (t + 1) = 8 * m' ^ 2 + 14 * m' + 6 := he2.mpr ⟨m, ht_end⟩
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; ring
    · rcases (J_pred_even_iff (t + 1)).mp hcur with ⟨m, hm1, hm2⟩
      have ht_start : t + 1 = 4 * m ^ 2 + m := by
        by_contra hne
        have := (J_pred_even_iff t).mpr ⟨m, by omega, by omega⟩
        rw [hprv] at this; cases this
      have h1 : ∃ m', 2 * (t + 1) = 8 * m' ^ 2 + 2 * m' := he1.mpr ⟨m, ht_start⟩
      have h2 : ¬ ∃ m', 2 * (t + 1) = 8 * m' ^ 2 + 14 * m' + 6 := by
        intro h; rcases he2.mp h with ⟨m', hm'⟩
        have := (J_pred_even_iff t).mpr ⟨m', by omega, by omega⟩
        rw [hprv] at this; cases this
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; ring
    · rcases (J_pred_even_iff (t + 1)).mp hcur with ⟨m1, ha1, hb1⟩
      rcases (J_pred_even_iff t).mp hprv with ⟨m2, ha2, hb2⟩
      have heqm : m1 = m2 := even_interval_unique ha1 hb1 ha2 hb2
      subst heqm
      have h1 : ¬ ∃ m, 2 * (t + 1) = 8 * m ^ 2 + 2 * m := by
        intro h; rcases he1.mp h with ⟨m, hm⟩
        have heq := even_interval_unique (m1 := m) (m2 := m1) (by omega) (by omega) ha2 hb2
        subst heq; omega
      have h2 : ¬ ∃ m, 2 * (t + 1) = 8 * m ^ 2 + 14 * m + 6 := by
        intro h; rcases he2.mp h with ⟨m, hm⟩
        have heq := even_interval_unique (m1 := m1) (m2 := m) ha1 hb1 (by omega) (by omega)
        subst heq; omega
      simp only [h1, h2, ↓reduceIte]; ring

lemma coeff_one_sub_X_sq_mul_J_odd (t : ℕ) :
    PowerSeries.coeff (2 * t + 1) ((1 - qX ^ 2) * J_ser) =
      PowerSeries.coeff (2 * t + 1) (U_ser + V_ser) := by
  classical
  rw [sub_mul, one_mul, map_sub, map_add, coeff_U_ser, coeff_V_ser]
  have hno1 : ¬ ∃ m : ℕ, 2 * t + 1 = 8 * m ^ 2 + 2 * m := by rintro ⟨m, hm⟩; omega
  have hno2 : ¬ ∃ m : ℕ, 2 * t + 1 = 8 * m ^ 2 + 14 * m + 6 := by rintro ⟨m, hm⟩; omega
  simp only [hno1, hno2, ↓reduceIte, sub_zero, zero_sub]
  cases t with
  | zero =>
    simp only [mul_zero, zero_add]
    rw [coeff_X_pow_mul_zero J_ser (by omega)]
    have h1 : ∃ m : ℕ, 1 = 8 * m ^ 2 + 6 * m + 1 := ⟨0, rfl⟩
    have h1' : ¬ ∃ m : ℕ, 1 = 8 * m ^ 2 + 10 * m + 3 := by rintro ⟨m, hm⟩; omega
    unfold J_ser
    rw [PowerSeries.coeff_mk]
    have hj1 : J_pred 1 = true := by decide
    simp only [h1, h1', hj1, ↓reduceIte]; ring
  | succ t =>
    have hshift : PowerSeries.coeff (2 * (t + 1) + 1) (qX ^ 2 * J_ser) =
        PowerSeries.coeff (2 * t + 1) J_ser := by
      have : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by ring
      rw [this]; simp [qX, PowerSeries.coeff_X_pow_mul]
    rw [hshift]
    unfold J_ser
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have ho1 : (∃ m : ℕ, 2 * (t + 1) + 1 = 8 * m ^ 2 + 6 * m + 1) ↔ (∃ m : ℕ, t + 1 = 4 * m ^ 2 + 3 * m) := by
      constructor <;> (rintro ⟨m, hm⟩; exact ⟨m, by omega⟩)
    have ho2 : (∃ m : ℕ, 2 * (t + 1) + 1 = 8 * m ^ 2 + 10 * m + 3) ↔ (∃ m : ℕ, t = 4 * m ^ 2 + 5 * m) := by
      constructor <;> (rintro ⟨m, hm⟩; exact ⟨m, by omega⟩)
    cases hcur : J_pred (2 * (t + 1) + 1) <;> cases hprv : J_pred (2 * t + 1)
    · have h1 : ¬ ∃ m, 2 * (t + 1) + 1 = 8 * m ^ 2 + 6 * m + 1 := by
        intro h; rcases ho1.mp h with ⟨m, hm⟩
        have := (J_pred_odd_iff (t + 1)).mpr ⟨m, by omega, by omega⟩
        rw [hcur] at this; cases this
      have h2 : ¬ ∃ m, 2 * (t + 1) + 1 = 8 * m ^ 2 + 10 * m + 3 := by
        intro h; rcases ho2.mp h with ⟨m, hm⟩
        have := (J_pred_odd_iff t).mpr ⟨m, by omega, by omega⟩
        rw [hprv] at this; cases this
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; ring
    · rcases (J_pred_odd_iff t).mp hprv with ⟨m, hm1, hm2⟩
      have ht_end : t = 4 * m ^ 2 + 5 * m := by
        by_contra hne
        have := (J_pred_odd_iff (t + 1)).mpr ⟨m, by omega, by omega⟩
        rw [hcur] at this; cases this
      have h1 : ¬ ∃ m', 2 * (t + 1) + 1 = 8 * m' ^ 2 + 6 * m' + 1 := by
        intro h; rcases ho1.mp h with ⟨m', hm'⟩
        have := (J_pred_odd_iff (t + 1)).mpr ⟨m', by omega, by omega⟩
        rw [hcur] at this; cases this
      have h2 : ∃ m', 2 * (t + 1) + 1 = 8 * m' ^ 2 + 10 * m' + 3 := ho2.mpr ⟨m, ht_end⟩
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; ring
    · rcases (J_pred_odd_iff (t + 1)).mp hcur with ⟨m, hm1, hm2⟩
      have ht_start : t + 1 = 4 * m ^ 2 + 3 * m := by
        by_contra hne
        have := (J_pred_odd_iff t).mpr ⟨m, by omega, by omega⟩
        rw [hprv] at this; cases this
      have h1 : ∃ m', 2 * (t + 1) + 1 = 8 * m' ^ 2 + 6 * m' + 1 := ho1.mpr ⟨m, ht_start⟩
      have h2 : ¬ ∃ m', 2 * (t + 1) + 1 = 8 * m' ^ 2 + 10 * m' + 3 := by
        intro h; rcases ho2.mp h with ⟨m', hm'⟩
        have := (J_pred_odd_iff t).mpr ⟨m', by omega, by omega⟩
        rw [hprv] at this; cases this
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; ring
    · rcases (J_pred_odd_iff (t + 1)).mp hcur with ⟨m1, ha1, hb1⟩
      rcases (J_pred_odd_iff t).mp hprv with ⟨m2, ha2, hb2⟩
      have heqm : m1 = m2 := odd_interval_unique ha1 hb1 ha2 hb2
      subst heqm
      have h1 : ¬ ∃ m, 2 * (t + 1) + 1 = 8 * m ^ 2 + 6 * m + 1 := by
        intro h; rcases ho1.mp h with ⟨m, hm⟩
        have heq := odd_interval_unique (m1 := m) (m2 := m1) (by omega) (by omega) ha2 hb2
        subst heq; omega
      have h2 : ¬ ∃ m, 2 * (t + 1) + 1 = 8 * m ^ 2 + 10 * m + 3 := by
        intro h; rcases ho2.mp h with ⟨m, hm⟩
        have heq := odd_interval_unique (m1 := m1) (m2 := m) ha1 hb1 (by omega) (by omega)
        subst heq; omega
      simp only [h1, h2, ↓reduceIte]; ring

/-- Exact identity `(1 - q^2) * J(q) = U(q) + V(q)`. -/
theorem one_sub_X_sq_mul_J : (1 - qX ^ 2) * J_ser = U_ser + V_ser := by
  apply PowerSeries.ext
  intro d
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hd : d = 2 * t := by omega
    rw [hd]; exact coeff_one_sub_X_sq_mul_J_even t
  · rw [ht]; exact coeff_one_sub_X_sq_mul_J_odd t

/-- Final exact algebraic decomposition of `H_1(q)`:
`H_1(q) = b(q) * J(q)^2 + P4(q)^2 * K(q) - P(q) * C_1(q)`. -/
theorem H1_decomposition :
    H1_ser = b_ser * J_ser ^ 2 + P4_inf ^ 2 * K_ser - P_inf * C1_ser := by
  have h2A : 2 * A1_ser = (1 - qX ^ 2) ^ 2 * J_ser ^ 2 + K_ser ^ 2 := by
    calc
      2 * A1_ser = 2 * (U_ser ^ 2 + V_ser ^ 2) := by rw [A1_eq_U_sq_add_V_sq]
      _ = (U_ser + V_ser) ^ 2 + (U_ser - V_ser) ^ 2 := by ring
      _ = ((1 - qX ^ 2) * J_ser) ^ 2 + K_ser ^ 2 := by rw [← one_sub_X_sq_mul_J, U_sub_V_eq_K]
      _ = (1 - qX ^ 2) ^ 2 * J_ser ^ 2 + K_ser ^ 2 := by ring
  have hGK : G_ser * K_ser ^ 2 = P4_inf ^ 2 * K_ser := by
    calc
      G_ser * K_ser ^ 2 = G_ser * (K_ser * K_ser) := by rw [sq]
      _ = G_ser * ((O_inf * P4_inf) * K_ser) := by rw [jacobi_K_identity]
      _ = (O_inf * G_ser) * P4_inf * K_ser := by ring
      _ = P4_inf * P4_inf * K_ser := by rw [O_inf_mul_G_ser]
      _ = P4_inf ^ 2 * K_ser := by rw [sq]
  calc
    H1_ser = 2 * G_ser * A1_ser - P_inf * C1_ser := H1_collapse
    _ = G_ser * (2 * A1_ser) - P_inf * C1_ser := by ring
    _ = G_ser * ((1 - qX ^ 2) ^ 2 * J_ser ^ 2 + K_ser ^ 2) - P_inf * C1_ser := by rw [h2A]
    _ = ((1 - qX ^ 2) ^ 2 * G_ser) * J_ser ^ 2 + G_ser * K_ser ^ 2 - P_inf * C1_ser := by ring
    _ = b_ser * J_ser ^ 2 + P4_inf ^ 2 * K_ser - P_inf * C1_ser := by unfold b_ser; rw [hGK]

end Tripod
