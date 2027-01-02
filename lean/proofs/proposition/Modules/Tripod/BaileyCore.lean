import Tripod.Jacobi
import Mathlib.Data.Int.Interval

open scoped BigOperators

namespace Tripod

/-- Primary mixed-weight tripod formal power series `W_{-1,-1,1}(q)`. -/
noncomputable def W1_ser : PS :=
  infSum (fun m => infSum (fun n =>
    qX ^ (m + 2 * n) *
      invQPochMon (-1) 2 2 m *
      invQPochMon (-1) 2 2 n *
      invQPochInfMon 1 (2 * (m + n) + 1) 2))

/-- Weighted mixed-weight tripod series `H_1(q) = (q^4; q^4)_inf * W_{-1,-1,1}(q)`. -/
noncomputable def H1_ser : PS := P4_inf * W1_ser

/-- Single-sum series `A_1(q) = sum_{m >= 0} q^m (q; q^2)_m / ((-q^2; q^2)_m (1 + q^{2m+1}))`. -/
noncomputable def A1_ser : PS :=
  infSum (fun m => qX ^ m * qPoch qX 2 m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1))

/-- Single-sum series `C_1(q) = sum_{m >= 0} q^m / ((-q^2; q^2)_m (1 + q^{2m+1}))`. -/
noncomputable def C1_ser : PS :=
  infSum (fun m => qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1))

/-- Doubly-differenced core series `b(q) = (1 - q^2)^2 * G(q)`. -/
noncomputable def b_ser : PS := (1 - qX ^ 2) ^ 2 * G_ser

/-- Helper: `(1 + qX^k) * geom (-1) k = 1` for `k > 0`. -/
lemma one_add_mul_geom_neg (k : ℕ) (hk : 0 < k) :
    (1 + qX ^ k) * geom (-1) k = 1 := by
  have h := one_sub_mul_geom (-1) k hk
  have hrew : (1 - PowerSeries.C (-1 : ℤ) * qX ^ k) = 1 + qX ^ k := by
    rw [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
  rwa [hrew] at h

/-- Helper: `(1 - qX^k) * geom 1 k = 1` for `k > 0`. -/
lemma one_sub_mul_geom_one (k : ℕ) (hk : 0 < k) :
    (1 - qX ^ k) * geom 1 k = 1 := by
  have h := one_sub_mul_geom 1 k hk
  rwa [map_one, one_mul] at h

/-- Helper: `invQPochInfMon s c step = geom s c * invQPochInfMon s (c + step) step`. -/
lemma invQPochInfMon_cons (s : ℤ) {c step : ℕ} (hc : 1 ≤ c) (hstep : 1 ≤ step) :
    invQPochInfMon s c step = geom s c * invQPochInfMon s (c + step) step := by
  unfold invQPochInfMon
  rw [infProd_cons (prodStable_invQPochMon s hc hstep)]
  simp only [mul_zero, add_zero]
  congr 1
  apply PowerSeries.ext
  intro d
  simp only [infProd, PowerSeries.coeff_mk]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have : c + step * (j + 1) = (c + step) + step * j := by ring
  rw [this]

/-- Helper: `EqMod N (invQPochInfMon s c step) 1` whenever `N < c`. -/
lemma eqMod_invQPochInfMon_one (s : ℤ) {c step N : ℕ} (hstep : 1 ≤ step) (hNc : N < c) :
    EqMod N (invQPochInfMon s c step) 1 := by
  have hc : 1 ≤ c := by omega
  have h1 := infProd_eqMod_prod_range (prodStable_invQPochMon s hc hstep) (N := N) (M := N) le_rfl
  have h2 : EqMod N (∏ j ∈ Finset.range N, geom s (c + step * j)) 1 := by
    have hprod := prod_range_eqMod_of_ge (f := fun j => geom s (c + step * j)) (N := N) (M := 0) (K := N)
      (Nat.zero_le N) (fun j _ _ => eqMod_geom_one s (c + step * j) N (by omega))
    simpa using hprod
  exact eqMod_trans h1 h2

/-- Helper: `O_inf * invQPochInfMon 1 (2 * m + 1) 2 = qPoch qX 2 m`. -/
lemma O_inf_mul_invQPochInf_odd (m : ℕ) :
    O_inf * invQPochInfMon 1 (2 * m + 1) 2 = qPoch qX 2 m := by
  have h1 : PowerSeries.coeff 0 qX = 0 := by simp [qX, PowerSeries.coeff_X]
  have hsplit := qPochInf_split h1 (by omega : 1 ≤ 2) m
  have hpow : qX * qX ^ (2 * m) = PowerSeries.C (1 : ℤ) * qX ^ (2 * m + 1) := by
    rw [map_one, one_mul, pow_succ']
  have hmul : qPochInf (PowerSeries.C (1 : ℤ) * qX ^ (2 * m + 1)) 2 *
      invQPochInfMon 1 (2 * m + 1) 2 = 1 :=
    qPochInf_mul_invQPochInfMon 1 (by omega) (by omega)
  calc
    O_inf * invQPochInfMon 1 (2 * m + 1) 2
        = qPoch qX 2 m * (qPochInf (qX * qX ^ (2 * m)) 2 * invQPochInfMon 1 (2 * m + 1) 2) := by
          unfold O_inf; rw [hsplit, mul_assoc]
    _ = qPoch qX 2 m * 1 := by rw [hpow, hmul]
    _ = qPoch qX 2 m := mul_one _

/-- Helper: `P4_inf * invQPochInfMon 1 (2 * m + 1) 2 = G_ser * qPoch qX 2 m`. -/
lemma P4_inf_mul_invQPochInf_odd (m : ℕ) :
    P4_inf * invQPochInfMon 1 (2 * m + 1) 2 = G_ser * qPoch qX 2 m := by
  calc
    P4_inf * invQPochInfMon 1 (2 * m + 1) 2
        = G_ser * (O_inf * invQPochInfMon 1 (2 * m + 1) 2) := by
          rw [← O_inf_mul_G_ser]; ring
    _ = G_ser * qPoch qX 2 m := by rw [O_inf_mul_invQPochInf_odd]

/-- Helper: `P4_inf * invD_inf = P_inf`. -/
lemma P4_inf_mul_invD_inf : P4_inf * invD_inf = P_inf := by
  calc
    P4_inf * invD_inf = P_inf * (D_inf * invD_inf) := by rw [← P_inf_mul_D_inf, mul_assoc]
    _ = P_inf * 1 := by rw [D_inf_mul_invD_inf]
    _ = P_inf := mul_one _

/-- Single-side telescoping collapse of the inner sum in `W1_ser`. -/
lemma inner_sum_collapse (m : ℕ) :
    infSum (fun n =>
      qX ^ (2 * n) * invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + n) + 1) 2) =
    geom (-1) (2 * m + 1) * (2 * invQPochInfMon 1 (2 * m + 1) 2 - invD_inf) := by
  let u : ℕ → PS := fun n => invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + n) + 1) 2
  let t : ℕ → PS := fun n => qX ^ (2 * n) * u n
  have hrel : ∀ n : ℕ, u n - u (n + 1) = qX ^ (2 * m + 1) * t n + t (n + 1) := by
    intro n
    have hstep1 : (1 - qX ^ (2 * (m + n) + 1)) * u n =
        invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2 := by
      dsimp only [u]
      rw [invQPochInfMon_cons 1 (c := 2 * (m + n) + 1) (step := 2) (by omega) (by omega)]
      have hidx : 2 * (m + n) + 1 + 2 = 2 * (m + (n + 1)) + 1 := by ring
      rw [hidx]
      calc
        (1 - qX ^ (2 * (m + n) + 1)) *
            (invQPochMon (-1) 2 2 n *
              (geom 1 (2 * (m + n) + 1) * invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2))
            = ((1 - qX ^ (2 * (m + n) + 1)) * geom 1 (2 * (m + n) + 1)) *
              (invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2) := by ring
        _ = 1 * (invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2) := by
              rw [one_sub_mul_geom_one _ (by omega)]
        _ = invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2 := one_mul _
    have hstep2 : (1 + qX ^ (2 * (n + 1))) * u (n + 1) =
        invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2 := by
      dsimp only [u]
      unfold invQPochMon
      rw [Finset.prod_range_succ]
      have hidx : 2 + 2 * n = 2 * (n + 1) := by ring
      rw [hidx]
      calc
        (1 + qX ^ (2 * (n + 1))) *
            ((∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) * geom (-1) (2 * (n + 1)) *
              invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2)
            = ((1 + qX ^ (2 * (n + 1))) * geom (-1) (2 * (n + 1))) *
              ((∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) *
                invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2) := by ring
        _ = 1 * ((∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) *
              invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2) := by
              rw [one_add_mul_geom_neg _ (by omega)]
        _ = (∏ j ∈ Finset.range n, geom (-1) (2 + 2 * j)) *
              invQPochInfMon 1 (2 * (m + (n + 1)) + 1) 2 := one_mul _
    have heq : (1 - qX ^ (2 * (m + n) + 1)) * u n = (1 + qX ^ (2 * (n + 1))) * u (n + 1) :=
      hstep1.trans hstep2.symm
    have hpow : qX ^ (2 * (m + n) + 1) = qX ^ (2 * m + 1) * qX ^ (2 * n) := by
      rw [← pow_add]; congr 1; ring
    dsimp only [t]
    rw [hpow] at heq
    have h1 : u n - qX ^ (2 * m + 1) * (qX ^ (2 * n) * u n) =
        u (n + 1) + qX ^ (2 * (n + 1)) * u (n + 1) := by
      calc
        u n - qX ^ (2 * m + 1) * (qX ^ (2 * n) * u n)
            = (1 - qX ^ (2 * m + 1) * qX ^ (2 * n)) * u n := by ring
        _ = (1 + qX ^ (2 * (n + 1))) * u (n + 1) := heq
        _ = u (n + 1) + qX ^ (2 * (n + 1)) * u (n + 1) := by ring
    calc
      u n - u (n + 1)
          = (u n - qX ^ (2 * m + 1) * (qX ^ (2 * n) * u n)) - u (n + 1) +
            qX ^ (2 * m + 1) * (qX ^ (2 * n) * u n) := by ring
      _ = qX ^ (2 * m + 1) * (qX ^ (2 * n) * u n) + qX ^ (2 * (n + 1)) * u (n + 1) := by
            rw [h1]; ring
  have hu_lim : ∀ n : ℕ, EqMod n (u n) invD_inf := by
    intro n
    have h1 : EqMod n (invQPochMon (-1) 2 2 n) invD_inf := by
      exact eqMod_symm (infProd_eqMod_prod_range (prodStable_invQPochMon (-1) (by omega) (by omega))
        (N := n) (M := n) le_rfl)
    have h2 : EqMod n (invQPochInfMon 1 (2 * (m + n) + 1) 2) 1 :=
      eqMod_invQPochInfMon_one 1 (by omega) (by omega)
    simpa [u, mul_one] using eqMod_mul h1 h2
  have htel : infSum (fun n => u n - u (n + 1)) = u 0 - invD_inf :=
    infSum_telescope hu_lim
  have ht_stable : SumStable t := by
    intro n d hdn
    exact coeff_X_pow_mul_zero (u n) (by omega)
  have ht_cons : infSum t = u 0 + infSum (fun n => t (n + 1)) := by
    rw [infSum_cons ht_stable]
    simp [t]
  have hmul : (1 + qX ^ (2 * m + 1)) * infSum t = 2 * u 0 - invD_inf := by
    have hsum : infSum (fun n => u n - u (n + 1)) =
        qX ^ (2 * m + 1) * infSum t + infSum (fun n => t (n + 1)) := by
      rw [infSum_congr hrel, infSum_add, infSum_mul_left _ ht_stable]
    have hshift : infSum (fun n => t (n + 1)) = infSum t - u 0 := by
      calc
        infSum (fun n => t (n + 1)) = (u 0 + infSum (fun n => t (n + 1))) - u 0 := by ring
        _ = infSum t - u 0 := by rw [← ht_cons]
    rw [hshift] at hsum
    have heq : qX ^ (2 * m + 1) * infSum t + (infSum t - u 0) = u 0 - invD_inf :=
      hsum.symm.trans htel
    calc
      (1 + qX ^ (2 * m + 1)) * infSum t
          = (qX ^ (2 * m + 1) * infSum t + (infSum t - u 0)) + u 0 := by ring
      _ = (u 0 - invD_inf) + u 0 := by rw [heq]
      _ = 2 * u 0 - invD_inf := by ring
  have hu0 : u 0 = invQPochInfMon 1 (2 * m + 1) 2 := by
    simp [u, invQPochMon]
  have hmain : infSum t = geom (-1) (2 * m + 1) * (2 * invQPochInfMon 1 (2 * m + 1) 2 - invD_inf) := by
    calc
      infSum t = ((1 + qX ^ (2 * m + 1)) * geom (-1) (2 * m + 1)) * infSum t := by
        rw [one_add_mul_geom_neg _ (by omega), one_mul]
      _ = geom (-1) (2 * m + 1) * ((1 + qX ^ (2 * m + 1)) * infSum t) := by ring
      _ = geom (-1) (2 * m + 1) * (2 * invQPochInfMon 1 (2 * m + 1) 2 - invD_inf) := by
        rw [hmul, hu0]
  have ht_eq : (fun n =>
      qX ^ (2 * n) * invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + n) + 1) 2) = t := by
    funext n; dsimp only [t, u]; ring
  rw [ht_eq]
  exact hmain

/-- Exact collapse `H_1(q) = 2 * G(q) * A_1(q) - P(q) * C_1(q)`. -/
theorem H1_collapse : H1_ser = 2 * G_ser * A1_ser - P_inf * C1_ser := by
  have hW : W1_ser = infSum (fun m =>
      qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1) *
        (2 * invQPochInfMon 1 (2 * m + 1) 2 - invD_inf)) := by
    unfold W1_ser
    apply infSum_congr
    intro m
    have ht_stable : SumStable (fun n =>
        qX ^ (2 * n) * invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + n) + 1) 2) := by
      intro n d hdn; dsimp only
      rw [mul_assoc (qX ^ (2 * n))]
      exact coeff_X_pow_mul_zero _ (by omega)
    have hpull : (infSum fun n =>
        qX ^ (m + 2 * n) * invQPochMon (-1) 2 2 m * invQPochMon (-1) 2 2 n *
          invQPochInfMon 1 (2 * (m + n) + 1) 2) =
        (qX ^ m * invQPochMon (-1) 2 2 m) *
          infSum (fun n =>
            qX ^ (2 * n) * invQPochMon (-1) 2 2 n * invQPochInfMon 1 (2 * (m + n) + 1) 2) := by
      rw [infSum_mul_left _ ht_stable]
      apply infSum_congr
      intro n
      rw [pow_add]; ring
    rw [hpull, inner_sum_collapse]
    ring
  have hstable_W : SumStable (fun m =>
      qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1) *
        (2 * invQPochInfMon 1 (2 * m + 1) 2 - invD_inf)) := by
    intro m d hdm; dsimp only
    rw [mul_assoc (qX ^ m), mul_assoc (qX ^ m)]
    exact coeff_X_pow_mul_zero _ hdm
  have hstable_A1 : SumStable (fun m =>
      qX ^ m * qPoch qX 2 m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) := by
    intro m d hdm; dsimp only
    rw [mul_assoc (qX ^ m), mul_assoc (qX ^ m)]
    exact coeff_X_pow_mul_zero _ hdm
  have hstable_C1 : SumStable (fun m =>
      qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) := by
    intro m d hdm; dsimp only
    rw [mul_assoc (qX ^ m)]
    exact coeff_X_pow_mul_zero _ hdm
  unfold H1_ser A1_ser C1_ser
  rw [hW, infSum_mul_left _ hstable_W, infSum_mul_left _ hstable_A1,
    infSum_mul_left _ hstable_C1, ← infSum_sub]
  apply infSum_congr
  intro m
  calc
    P4_inf *
        (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1) *
          (2 * invQPochInfMon 1 (2 * m + 1) 2 - invD_inf))
        = 2 * (P4_inf * invQPochInfMon 1 (2 * m + 1) 2) *
            (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) -
          (P4_inf * invD_inf) *
            (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) := by ring
    _ = 2 * (G_ser * qPoch qX 2 m) *
            (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) -
          P_inf *
            (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) := by
          rw [P4_inf_mul_invQPochInf_odd, P4_inf_mul_invD_inf]
    _ = 2 * G_ser * (qX ^ m * qPoch qX 2 m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) -
          P_inf * (qX ^ m * invQPochMon (-1) 2 2 m * geom (-1) (2 * m + 1)) := by ring

/-- Andrews-Warnaar basis series `S_k(q)`. -/
noncomputable def S_ser (k : ℕ) : PS :=
  infSum (fun n =>
    qX ^ (k + n) * qPoch qX 1 (2 * (k + n)) * geom (-1) (2 * (k + n) + 1) *
      invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * k + n))

/-- Splitting `(q; q)_{2(k+n)} = (q; q)_{2k} * (q^{2k+1}; q^2)_n * (q^{2k+2}; q^2)_n`. -/
lemma qPoch_one_two_add (k n : ℕ) :
    qPoch qX 1 (2 * (k + n)) =
      qPoch qX 1 (2 * k) * qPoch (qX ^ (2 * k + 1)) 2 n * qPoch (qX ^ (2 * k + 2)) 2 n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    have h2 : 2 * (k + (n + 1)) = 2 * (k + n) + 1 + 1 := by ring
    unfold qPoch at ih ⊢
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have e1 : qX * qX ^ (1 * (2 * (k + n))) = qX ^ (2 * k + 1) * qX ^ (2 * n) := by
      rw [one_mul, ← pow_succ', ← pow_add]; congr 1; ring
    have e2 : qX * qX ^ (1 * (2 * (k + n) + 1)) = qX ^ (2 * k + 2) * qX ^ (2 * n) := by
      rw [one_mul, ← pow_succ', ← pow_add]; congr 1; ring
    rw [e1, e2]; ring

/-- Splitting `(q; q)_{2k} = (q; q^2)_k * (q^2; q^2)_k`. -/
lemma qPoch_one_even_split (k : ℕ) :
    qPoch qX 1 (2 * k) = qPoch qX 2 k * qPoch (qX ^ 2) 2 k := by
  induction k with
  | zero => simp [qPoch]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    unfold qPoch at ih ⊢
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have e1 : qX * qX ^ (1 * (2 * k)) = qX * qX ^ (2 * k) := by rw [one_mul]
    have e2 : qX * qX ^ (1 * (2 * k + 1)) = qX ^ 2 * qX ^ (2 * k) := by
      rw [one_mul, ← pow_succ', ← pow_add]; congr 1; ring
    rw [e1, e2]; ring

/-- Splitting `invQPochMon 1 2 2 (2 * k + n + 1)`. -/
lemma invQPochMon_two_split (k n : ℕ) :
    invQPochMon 1 2 2 (2 * k + n + 1) =
      invQPochMon 1 2 2 (2 * k + 1) * invQPochMon 1 (4 * k + 4) 2 n := by
  unfold invQPochMon
  have h : 2 * k + n + 1 = (2 * k + 1) + n := by ring
  rw [h, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have : 2 + 2 * (2 * k + 1 + j) = 4 * k + 4 + 2 * j := by ring
  rw [this]

/-- Recurrence `S_k - q^{2k+1} S_{k+1} = q^k` proved directly from `q_gauss_monomial`. -/
theorem S_ser_rec (k : ℕ) : S_ser k - qX ^ (2 * k + 1) * S_ser (k + 1) = qX ^ k := by
  let g : ℕ → PS := fun n =>
    qX ^ (k + n) * qPoch qX 1 (2 * (k + n)) *
      invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * k + n + 1)
  have hstep1 : S_ser k - qX ^ (2 * k + 1) * S_ser (k + 1) =
      (1 - qX ^ (2 * k + 1)) * infSum g := by
    have hst_Sk : SumStable (fun n =>
        qX ^ (k + n) * qPoch qX 1 (2 * (k + n)) * geom (-1) (2 * (k + n) + 1) *
          invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * k + n)) := by
      intro n d hdn; dsimp only
      rw [mul_assoc (qX ^ (k + n)), mul_assoc (qX ^ (k + n)), mul_assoc (qX ^ (k + n))]
      exact coeff_X_pow_mul_zero _ (by omega)
    have hst_Sk1 : SumStable (fun n =>
        qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
          invQPochMon 1 2 2 n * invQPochMon 1 2 2 (2 * (k + 1) + n)) := by
      intro n d hdn; dsimp only
      rw [mul_assoc (qX ^ (k + 1 + n)), mul_assoc (qX ^ (k + 1 + n)), mul_assoc (qX ^ (k + 1 + n))]
      exact coeff_X_pow_mul_zero _ (by omega)
    have hst_g : SumStable g := by
      intro n d hdn; dsimp only [g]
      rw [mul_assoc (qX ^ (k + n)), mul_assoc (qX ^ (k + n))]
      exact coeff_X_pow_mul_zero _ (by omega)
    unfold S_ser
    conv_rhs => rw [infSum_cons hst_g, mul_add, infSum_mul_left _ (sumStable_shift hst_g)]
    rw [infSum_cons hst_Sk, infSum_mul_left _ hst_Sk1, add_sub_assoc, ← infSum_sub]
    congr 1
    · dsimp only [g]
      have hprod : invQPochMon 1 2 2 (2 * k + 0 + 1) =
          invQPochMon 1 2 2 (2 * k + 0) * geom 1 (4 * k + 2) := by
        unfold invQPochMon
        rw [Nat.add_zero, Finset.prod_range_succ]
        congr 1
        have : 2 + 2 * (2 * k) = 4 * k + 2 := by ring
        rw [this]
      have hgeom : geom (-1) (2 * k + 1) = (1 - qX ^ (2 * k + 1)) * geom 1 (4 * k + 2) := by
        have hdiff : (1 + qX ^ (2 * k + 1)) * (1 - qX ^ (2 * k + 1)) = 1 - qX ^ (4 * k + 2) := by
          have : qX ^ (2 * k + 1) * qX ^ (2 * k + 1) = qX ^ (4 * k + 2) := by
            rw [← pow_add]; congr 1; ring
          calc
            (1 + qX ^ (2 * k + 1)) * (1 - qX ^ (2 * k + 1))
                = 1 - qX ^ (2 * k + 1) * qX ^ (2 * k + 1) := by ring
            _ = 1 - qX ^ (4 * k + 2) := by rw [this]
        calc
          geom (-1) (2 * k + 1)
              = geom (-1) (2 * k + 1) * ((1 - qX ^ (4 * k + 2)) * geom 1 (4 * k + 2)) := by
                rw [one_sub_mul_geom_one _ (by omega), mul_one]
          _ = ((1 + qX ^ (2 * k + 1)) * geom (-1) (2 * k + 1)) *
                ((1 - qX ^ (2 * k + 1)) * geom 1 (4 * k + 2)) := by
                rw [← hdiff]; ring
          _ = (1 - qX ^ (2 * k + 1)) * geom 1 (4 * k + 2) := by
                rw [one_add_mul_geom_neg _ (by omega), one_mul]
      rw [hprod, Nat.add_zero, hgeom]; ring
    · apply infSum_congr
      intro n
      dsimp only [g]
      have hkn : k + (n + 1) = k + 1 + n := by omega
      have h2k : 2 * (k + 1) + n = 2 * k + (n + 1) + 1 := by omega
      rw [hkn, h2k]
      have hA : invQPochMon 1 2 2 (2 * k + (n + 1)) =
          (1 - qX ^ (4 * k + 2 * n + 4)) * invQPochMon 1 2 2 (2 * k + (n + 1) + 1) := by
        unfold invQPochMon
        rw [Finset.prod_range_succ]
        have hi : 2 + 2 * (2 * k + (n + 1)) = 4 * k + 2 * n + 4 := by ring
        rw [hi]
        calc
          ∏ j ∈ Finset.range (2 * k + (n + 1)), geom 1 (2 + 2 * j)
              = ((1 - qX ^ (4 * k + 2 * n + 4)) * geom 1 (4 * k + 2 * n + 4)) *
                  ∏ j ∈ Finset.range (2 * k + (n + 1)), geom 1 (2 + 2 * j) := by
                rw [one_sub_mul_geom_one _ (by omega), one_mul]
          _ = (1 - qX ^ (4 * k + 2 * n + 4)) *
                ((∏ j ∈ Finset.range (2 * k + (n + 1)), geom 1 (2 + 2 * j)) *
                  geom 1 (4 * k + 2 * n + 4)) := by ring
      have hB : invQPochMon 1 2 2 n =
          (1 - qX ^ (2 * n + 2)) * invQPochMon 1 2 2 (n + 1) := by
        unfold invQPochMon
        rw [Finset.prod_range_succ]
        have hi : 2 + 2 * n = 2 * n + 2 := by ring
        rw [hi]
        calc
          ∏ j ∈ Finset.range n, geom 1 (2 + 2 * j)
              = ((1 - qX ^ (2 * n + 2)) * geom 1 (2 * n + 2)) *
                  ∏ j ∈ Finset.range n, geom 1 (2 + 2 * j) := by
                rw [one_sub_mul_geom_one _ (by omega), one_mul]
          _ = (1 - qX ^ (2 * n + 2)) *
                ((∏ j ∈ Finset.range n, geom 1 (2 + 2 * j)) * geom 1 (2 * n + 2)) := by ring
      have hfac : (1 - qX ^ (4 * k + 2 * n + 4)) - qX ^ (2 * k + 1) * (1 - qX ^ (2 * n + 2)) =
          (1 - qX ^ (2 * k + 1)) * (1 + qX ^ (2 * (k + 1 + n) + 1)) := by
        have e1 : qX ^ (2 * k + 1) * qX ^ (2 * n + 2) = qX ^ (2 * (k + 1 + n) + 1) := by
          rw [← pow_add]; congr 1; ring
        have e2 : qX ^ (2 * k + 1) * qX ^ (2 * (k + 1 + n) + 1) = qX ^ (4 * k + 2 * n + 4) := by
          rw [← pow_add]; congr 1; ring
        calc
          (1 - qX ^ (4 * k + 2 * n + 4)) - qX ^ (2 * k + 1) * (1 - qX ^ (2 * n + 2))
              = 1 - qX ^ (4 * k + 2 * n + 4) - qX ^ (2 * k + 1) +
                qX ^ (2 * k + 1) * qX ^ (2 * n + 2) := by ring
          _ = 1 - qX ^ (2 * k + 1) * qX ^ (2 * (k + 1 + n) + 1) - qX ^ (2 * k + 1) +
                qX ^ (2 * (k + 1 + n) + 1) := by rw [e1, e2]
          _ = (1 - qX ^ (2 * k + 1)) * (1 + qX ^ (2 * (k + 1 + n) + 1)) := by ring
      rw [hA, hB]
      calc
        qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
            invQPochMon 1 2 2 (n + 1) *
            ((1 - qX ^ (4 * k + 2 * n + 4)) * invQPochMon 1 2 2 (2 * k + (n + 1) + 1)) -
          qX ^ (2 * k + 1) *
            (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) * geom (-1) (2 * (k + 1 + n) + 1) *
              ((1 - qX ^ (2 * n + 2)) * invQPochMon 1 2 2 (n + 1)) *
              invQPochMon 1 2 2 (2 * k + (n + 1) + 1))
            = ((1 - qX ^ (4 * k + 2 * n + 4)) - qX ^ (2 * k + 1) * (1 - qX ^ (2 * n + 2))) *
              geom (-1) (2 * (k + 1 + n) + 1) *
              (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) *
                invQPochMon 1 2 2 (n + 1) * invQPochMon 1 2 2 (2 * k + (n + 1) + 1)) := by ring
        _ = (1 - qX ^ (2 * k + 1)) *
              ((1 + qX ^ (2 * (k + 1 + n) + 1)) * geom (-1) (2 * (k + 1 + n) + 1)) *
              (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) *
                invQPochMon 1 2 2 (n + 1) * invQPochMon 1 2 2 (2 * k + (n + 1) + 1)) := by
              rw [hfac]; ring
        _ = (1 - qX ^ (2 * k + 1)) *
              (qX ^ (k + 1 + n) * qPoch qX 1 (2 * (k + 1 + n)) *
                invQPochMon 1 2 2 (n + 1) * invQPochMon 1 2 2 (2 * k + (n + 1) + 1)) := by
              rw [one_add_mul_geom_neg _ (by omega), mul_one]
  rw [hstep1]
  let Gsum : PS := infSum (fun n =>
    qPoch (qX ^ (2 * k + 1)) 2 n * qPoch (qX ^ (2 * k + 2)) 2 n *
      invQPochMon 1 2 2 n * invQPochMon 1 (4 * k + 4) 2 n * (qX ^ 1) ^ n)
  have hst_Gsum : SumStable (fun n =>
      qPoch (qX ^ (2 * k + 1)) 2 n * qPoch (qX ^ (2 * k + 2)) 2 n *
        invQPochMon 1 2 2 n * invQPochMon 1 (4 * k + 4) 2 n * (qX ^ 1) ^ n) := by
    intro n d hdn; dsimp only
    rw [pow_one]
    exact coeff_mul_X_pow_zero _ hdn
  have hg_eq : infSum g =
      (qX ^ k * qPoch qX 1 (2 * k) * invQPochMon 1 2 2 (2 * k + 1)) * Gsum := by
    dsimp only [Gsum]
    rw [infSum_mul_left _ hst_Gsum]
    apply infSum_congr
    intro n
    dsimp only [g]
    rw [pow_add, pow_one, qPoch_one_two_add, invQPochMon_two_split]; ring
  rw [hg_eq]
  have hQ : qPochInf (qX ^ (4 * k + 4)) 2 * qPochInf (qX ^ 1) 2 * Gsum =
      qPochInf (qX ^ (2 * k + 2)) 2 * qPochInf (qX ^ (2 * k + 3)) 2 := by
    have h := q_gauss_monomial (ca := 2 * k + 1) (cb := 2 * k + 2) (cz := 1) (step := 2)
      (by omega) (by omega) (by omega) (by omega)
    have h1 : (2 * k + 1) + (2 * k + 2) + 1 = 4 * k + 4 := by ring
    have h2 : (2 * k + 1) + 1 = 2 * k + 2 := by ring
    have h3 : (2 * k + 2) + 1 = 2 * k + 3 := by ring
    rw [h1, h2, h3] at h
    exact h
  have h0_4k4 : PowerSeries.coeff 0 (qX ^ (4 * k + 4)) = 0 := by
    simp [qX, PowerSeries.coeff_X_pow]
  have h0_1 : PowerSeries.coeff 0 qX = 0 := by simp [qX, PowerSeries.coeff_X]
  have h0_2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hU0 : PowerSeries.coeff 0
      (qPochInf (qX ^ (4 * k + 4)) 2 * qPochInf qX 2 * qPoch (qX ^ 2) 2 (2 * k + 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_qPochInf h0_4k4 (by omega), coeff_zero_qPochInf h0_1 (by omega),
      coeff_zero_qPoch _ _ _ h0_2, one_mul, one_mul]
  apply mul_left_cancel_unit hU0
  have hinv : qPoch (qX ^ 2) 2 (2 * k + 1) * invQPochMon 1 2 2 (2 * k + 1) = 1 := by
    have h := qPoch_mul_invQPochMon 1 2 2 (2 * k + 1) (by omega)
    rwa [map_one, one_mul] at h
  have hodd_split : qPochInf qX 2 = qPoch qX 2 k * (1 - qX ^ (2 * k + 1)) *
      qPochInf (qX ^ (2 * k + 3)) 2 := by
    have h1 := qPochInf_split h0_1 (by omega : 1 ≤ 2) k
    have h2 : qX * qX ^ (2 * k) = qX ^ (2 * k + 1) := by rw [pow_succ']
    have h0_2k1 : PowerSeries.coeff 0 (qX ^ (2 * k + 1)) = 0 := by
      simp [qX, PowerSeries.coeff_X_pow]
    have h3 := qPochInf_cons h0_2k1 (by omega : 1 ≤ 2)
    have h4 : qX ^ (2 * k + 1) * qX ^ 2 = qX ^ (2 * k + 3) := by rw [← pow_add]
    rw [h1, h2, h3, h4, mul_assoc]
  have heven_split1 : qPochInf (qX ^ 2) 2 = qPoch (qX ^ 2) 2 k * qPochInf (qX ^ (2 * k + 2)) 2 := by
    have h1 := qPochInf_split h0_2 (by omega : 1 ≤ 2) k
    have h2 : qX ^ 2 * qX ^ (2 * k) = qX ^ (2 * k + 2) := by rw [← pow_add]; congr 1; ring
    rwa [h2] at h1
  have heven_split2 : qPochInf (qX ^ 2) 2 =
      qPoch (qX ^ 2) 2 (2 * k + 1) * qPochInf (qX ^ (4 * k + 4)) 2 := by
    have h1 := qPochInf_split h0_2 (by omega : 1 ≤ 2) (2 * k + 1)
    have h2 : qX ^ 2 * qX ^ (2 * (2 * k + 1)) = qX ^ (4 * k + 4) := by rw [← pow_add]; congr 1; ring
    rwa [h2] at h1
  rw [pow_one] at hQ
  calc
    qPochInf (qX ^ (4 * k + 4)) 2 * qPochInf qX 2 * qPoch (qX ^ 2) 2 (2 * k + 1) *
        ((1 - qX ^ (2 * k + 1)) * (qX ^ k * qPoch qX 1 (2 * k) * invQPochMon 1 2 2 (2 * k + 1) * Gsum))
        = qX ^ k * ((1 - qX ^ (2 * k + 1)) * qPoch qX 1 (2 * k)) *
          (qPoch (qX ^ 2) 2 (2 * k + 1) * invQPochMon 1 2 2 (2 * k + 1)) *
          (qPochInf (qX ^ (4 * k + 4)) 2 * qPochInf qX 2 * Gsum) := by ring
    _ = qX ^ k * ((1 - qX ^ (2 * k + 1)) * (qPoch qX 2 k * qPoch (qX ^ 2) 2 k)) * 1 *
          (qPochInf (qX ^ (2 * k + 2)) 2 * qPochInf (qX ^ (2 * k + 3)) 2) := by
          rw [hinv, hQ, qPoch_one_even_split]
    _ = qX ^ k * (qPoch qX 2 k * (1 - qX ^ (2 * k + 1)) * qPochInf (qX ^ (2 * k + 3)) 2) *
          (qPoch (qX ^ 2) 2 k * qPochInf (qX ^ (2 * k + 2)) 2) := by ring
    _ = qX ^ k * qPochInf qX 2 * qPochInf (qX ^ 2) 2 := by rw [← hodd_split, ← heven_split1]
    _ = qX ^ k * qPochInf qX 2 * (qPoch (qX ^ 2) 2 (2 * k + 1) * qPochInf (qX ^ (4 * k + 4)) 2) := by
          rw [heven_split2]
    _ = qPochInf (qX ^ (4 * k + 4)) 2 * qPochInf qX 2 * qPoch (qX ^ 2) 2 (2 * k + 1) * qX ^ k := by
          ring

/-- Closed form `q^{k^2} S_k = sum_{j >= 0} q^{(k+j)(k+j+1)}`. -/
theorem S_ser_eval (k : ℕ) :
    qX ^ (k ^ 2) * S_ser k = infSum (fun j => qX ^ ((k + j) * (k + j + 1))) := by
  let T : ℕ → PS := fun j => qX ^ ((k + j) ^ 2) * S_ser (k + j)
  have hdiff : ∀ j : ℕ, T j - T (j + 1) = qX ^ ((k + j) * (k + j + 1)) := by
    intro j
    dsimp only [T]
    have hpow : (k + (j + 1)) ^ 2 = (k + j) ^ 2 + (2 * (k + j) + 1) := by ring
    have h1 : k + (j + 1) = (k + j) + 1 := by omega
    rw [hpow, pow_add, h1]
    calc
      qX ^ ((k + j) ^ 2) * S_ser (k + j) -
          qX ^ ((k + j) ^ 2) * qX ^ (2 * (k + j) + 1) * S_ser (k + j + 1)
          = qX ^ ((k + j) ^ 2) * (S_ser (k + j) - qX ^ (2 * (k + j) + 1) * S_ser (k + j + 1)) := by
            ring
      _ = qX ^ ((k + j) ^ 2) * qX ^ (k + j) := by rw [S_ser_rec]
      _ = qX ^ ((k + j) * (k + j + 1)) := by rw [← pow_add]; congr 1; ring
  have hlim1 : ∀ j : ℕ, EqMod j (T (j + 1)) 0 := by
    intro j d hdj
    rw [map_zero]
    dsimp only [T]
    have hgt : d < (k + (j + 1)) ^ 2 := by
      have h1 : k + (j + 1) ≤ (k + (j + 1)) * (k + (j + 1)) := Nat.le_mul_self _
      rw [sq]; omega
    exact coeff_X_pow_mul_zero _ hgt
  have htel := infSum_telescope hlim1
  rw [sub_zero] at htel
  have hst : SumStable (fun j => qX ^ ((k + j) * (k + j + 1))) := by
    intro j d hdj
    have hne : d ≠ (k + j) * (k + j + 1) := by
      have h1 : k + j ≤ (k + j) * (k + j + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    simp [qX, PowerSeries.coeff_X_pow, hne]
  have hT0 : T 0 = qX ^ (k ^ 2) * S_ser k := by simp [T]
  rw [infSum_cons hst, ← hT0]
  have htail : infSum (fun j => qX ^ ((k + (j + 1)) * (k + (j + 1) + 1))) = T 1 := by
    rw [← htel]
    exact infSum_congr (fun j => (hdiff (j + 1)).symm)
  rw [htail, ← hdiff 0]
  ring

/-- Signed `q`-binomial coefficient `qBinomZ step n k` extended by `0` for `k < 0`. -/
noncomputable def qBinomZ (step n : ℕ) (k : ℤ) : PS :=
  if 0 ≤ k then qBinom step n k.toNat else 0

lemma qBinomZ_of_neg (step n : ℕ) {k : ℤ} (hk : k < 0) : qBinomZ step n k = 0 := by
  unfold qBinomZ
  have h : ¬ (0 ≤ k) := by omega
  simp only [h, ↓reduceIte]

lemma qBinomZ_of_gt (step n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) : qBinomZ step n k = 0 := by
  unfold qBinomZ
  split_ifs with h
  · exact qBinom_eq_zero_of_gt step n k.toNat (by omega)
  · rfl

lemma qBinomZ_symm {step : ℕ} (hstep : 1 ≤ step) (n : ℕ) (k : ℤ) :
    qBinomZ step n ((n : ℤ) - k) = qBinomZ step n k := by
  by_cases h1 : k < 0
  · rw [qBinomZ_of_neg _ _ h1, qBinomZ_of_gt _ _ (by omega)]
  · by_cases h2 : (n : ℤ) < k
    · rw [qBinomZ_of_gt _ _ h2, qBinomZ_of_neg _ _ (by omega)]
    · unfold qBinomZ
      have ha : 0 ≤ (n : ℤ) - k := by omega
      have hb : 0 ≤ k := by omega
      simp only [ha, hb, ↓reduceIte]
      have hsub : ((n : ℤ) - k).toNat = n - k.toNat := by omega
      rw [hsub]
      exact qBinom_symm hstep (by omega)

lemma qBinomZ_pascal (step n : ℕ) (k : ℤ) :
    qBinomZ step (n + 1) k =
      qBinomZ step n k + qX ^ (step * ((n + 1 : ℤ) - k).toNat) * qBinomZ step n (k - 1) := by
  by_cases hk0 : k < 0
  · rw [qBinomZ_of_neg _ _ hk0, qBinomZ_of_neg _ _ hk0, qBinomZ_of_neg _ _ (by omega),
      mul_zero, add_zero]
  · by_cases hkz : k = 0
    · subst hkz
      unfold qBinomZ
      simp [qBinom_zero_right]
    · have hk1 : 0 ≤ k := by omega
      have hk2 : 0 ≤ k - 1 := by omega
      have hkm : k.toNat = (k - 1).toNat + 1 := by omega
      unfold qBinomZ
      simp only [hk1, hk2, ↓reduceIte, hkm, qBinom]
      by_cases hle : k ≤ (n + 1 : ℤ)
      · have hexp : n - (k - 1).toNat = ((n + 1 : ℤ) - k).toNat := by omega
        rw [hexp]
      · have hgt : n < (k - 1).toNat := by omega
        rw [qBinom_eq_zero_of_gt step n (k - 1).toNat hgt, mul_zero, mul_zero]

lemma qBinomZ_pascal_alt {step : ℕ} (hstep : 1 ≤ step) (n : ℕ) (k : ℤ) :
    qBinomZ step (n + 1) k =
      qX ^ (step * k.toNat) * qBinomZ step n k + qBinomZ step n (k - 1) := by
  by_cases hk0 : k < 0
  · rw [qBinomZ_of_neg _ _ hk0, qBinomZ_of_neg _ _ hk0, qBinomZ_of_neg _ _ (by omega),
      mul_zero, add_zero]
  · by_cases hkz : k = 0
    · subst hkz
      unfold qBinomZ
      simp [qBinom_zero_right]
    · have hk1 : 0 ≤ k := by omega
      have hk2 : 0 ≤ k - 1 := by omega
      have hkm : k.toNat = (k - 1).toNat + 1 := by omega
      unfold qBinomZ
      simp only [hk1, hk2, ↓reduceIte, hkm]
      exact qBinom_pascal_alt hstep n (k - 1).toNat

/-- Helper: `qBinom 2 n k * invQPochMon 1 2 2 n = invQPochMon 1 2 2 k * invQPochMon 1 2 2 (n - k)`. -/
lemma qBinom_mul_invQPochMon_two {n k : ℕ} (hk : k ≤ n) :
    qBinom 2 n k * invQPochMon 1 2 2 n =
      invQPochMon 1 2 2 k * invQPochMon 1 2 2 (n - k) := by
  have h0 : PowerSeries.coeff 0 (qPoch (qX ^ 2) 2 n) = 1 :=
    coeff_zero_qPoch _ _ _ (by simp [qX, PowerSeries.coeff_X_pow])
  apply mul_left_cancel_unit h0
  have hinv : ∀ m, qPoch (qX ^ 2) 2 m * invQPochMon 1 2 2 m = 1 := fun m => by
    have h := qPoch_mul_invQPochMon 1 2 2 m (by omega)
    rwa [map_one, one_mul] at h
  calc
    qPoch (qX ^ 2) 2 n * (qBinom 2 n k * invQPochMon 1 2 2 n)
        = qBinom 2 n k * (qPoch (qX ^ 2) 2 n * invQPochMon 1 2 2 n) := by ring
    _ = qBinom 2 n k * 1 := by rw [hinv]
    _ = qBinom 2 n k * (qPoch (qX ^ 2) 2 k * invQPochMon 1 2 2 k) *
          (qPoch (qX ^ 2) 2 (n - k) * invQPochMon 1 2 2 (n - k)) := by
          rw [hinv, hinv, mul_one, mul_one]
    _ = (qBinom 2 n k * qPoch (qX ^ 2) 2 k * qPoch (qX ^ 2) 2 (n - k)) *
          (invQPochMon 1 2 2 k * invQPochMon 1 2 2 (n - k)) := by ring
    _ = qPoch (qX ^ 2) 2 n * (invQPochMon 1 2 2 k * invQPochMon 1 2 2 (n - k)) := by
          rw [qBinom_mul_qPoch 2 n k hk]

/-- Splitting `(q^2; q^2)_{2m} = (q^2; q^4)_m * (q^4; q^4)_m`. -/
lemma qPoch_two_even_split (m : ℕ) :
    qPoch (qX ^ 2) 2 (2 * m) = qPoch (qX ^ 2) 4 m * qPoch (qX ^ 4) 4 m := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    unfold qPoch at ih ⊢
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have e1 : qX ^ 2 * qX ^ (2 * (2 * m)) = qX ^ 2 * qX ^ (4 * m) := by
      congr 1; congr 1; ring
    have e2 : qX ^ 2 * qX ^ (2 * (2 * m + 1)) = qX ^ 4 * qX ^ (4 * m) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [e1, e2]; ring

/-- Splitting `(q^4; q^4)_m = (q^2; q^2)_m * (-q^2; q^2)_m`. -/
lemma qPoch_four_split (m : ℕ) :
    qPoch (qX ^ 4) 4 m = qPoch (qX ^ 2) 2 m * qPoch (-(qX ^ 2)) 2 m := by
  unfold qPoch
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have e : (qX ^ 2 * qX ^ (2 * j)) * (qX ^ 2 * qX ^ (2 * j)) = qX ^ 4 * qX ^ (4 * j) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  calc
    1 - qX ^ 4 * qX ^ (4 * j)
        = 1 - (qX ^ 2 * qX ^ (2 * j)) * (qX ^ 2 * qX ^ (2 * j)) := by rw [e]
    _ = (1 - qX ^ 2 * qX ^ (2 * j)) * (1 - -(qX ^ 2) * qX ^ (2 * j)) := by ring

/-- Splitting `(q^2; q^4)_m = (q; q^2)_m * (-q; q^2)_m`. -/
lemma qPoch_two_four_split (m : ℕ) :
    qPoch (qX ^ 2) 4 m = qPoch qX 2 m * qPoch (-qX) 2 m := by
  unfold qPoch
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have e : (qX * qX ^ (2 * j)) * (qX * qX ^ (2 * j)) = qX ^ 2 * qX ^ (4 * j) := by
    rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
  calc
    1 - qX ^ 2 * qX ^ (4 * j)
        = 1 - (qX * qX ^ (2 * j)) * (qX * qX ^ (2 * j)) := by rw [e]
    _ = (1 - qX * qX ^ (2 * j)) * (1 - -qX * qX ^ (2 * j)) := by ring

/-- Finite Bailey Pair 1:
`qBinom 2 (2m) m + sum_{j=0}^{m-1} 2 * (-1)^(j+1) * q^(2*(j+1)^2) * qBinom 2 (2m) (m+j+1) = (q^2; q^4)_m`. -/
theorem bailey_pair_1 (m : ℕ) :
    qBinom 2 (2 * m) m +
      ∑ j ∈ Finset.range m,
        2 * PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (2 * (j + 1) ^ 2) *
          qBinom 2 (2 * m) (m + (j + 1)) =
      qPoch (qX ^ 2) 4 m := by
  let f : ℕ → PS := fun i =>
    PowerSeries.C ((-1 : ℤ) ^ i) * qX ^ (i * (i - 1)) * invQPochMon 1 2 2 i
  let g : ℕ → PS := fun j =>
    qX ^ (j * (j - 1)) * invQPochMon 1 2 2 j
  let f' : ℕ → PS := fun i => qX ^ (2 * i) * f i
  let g' : ℕ → PS := fun j => qX ^ (2 * j) * g j
  let C : ℕ → PS := fun N => ∑ i ∈ Finset.range (N + 1), f i * g (N - i)
  have hf_rec : ∀ i : ℕ, f (i + 1) = f' (i + 1) - f' i := by
    intro i
    dsimp only [f, f']
    have hinv : (1 - qX ^ (2 * (i + 1))) * invQPochMon 1 2 2 (i + 1) = invQPochMon 1 2 2 i := by
      unfold invQPochMon
      rw [Finset.prod_range_succ]
      have hi : 2 + 2 * i = 2 * (i + 1) := by ring
      rw [hi]
      calc
        (1 - qX ^ (2 * (i + 1))) *
            ((∏ j ∈ Finset.range i, geom 1 (2 + 2 * j)) * geom 1 (2 * (i + 1)))
            = ((1 - qX ^ (2 * (i + 1))) * geom 1 (2 * (i + 1))) *
              ∏ j ∈ Finset.range i, geom 1 (2 + 2 * j) := by ring
        _ = ∏ j ∈ Finset.range i, geom 1 (2 + 2 * j) := by
              rw [one_sub_mul_geom_one _ (by omega), one_mul]
    have hexp : (i + 1) * (i + 1 - 1) = 2 * i + i * (i - 1) := by
      cases i with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hsign : PowerSeries.C ((-1 : ℤ) ^ (i + 1)) = - PowerSeries.C ((-1 : ℤ) ^ i) := by
      rw [pow_succ, mul_neg_one, map_neg]
    have hdiff : f (i + 1) - f' (i + 1) = - f' i := by
      dsimp only [f, f']
      calc
        PowerSeries.C ((-1 : ℤ) ^ (i + 1)) * qX ^ ((i + 1) * (i + 1 - 1)) * invQPochMon 1 2 2 (i + 1) -
            qX ^ (2 * (i + 1)) *
              (PowerSeries.C ((-1 : ℤ) ^ (i + 1)) * qX ^ ((i + 1) * (i + 1 - 1)) * invQPochMon 1 2 2 (i + 1))
            = PowerSeries.C ((-1 : ℤ) ^ (i + 1)) * qX ^ ((i + 1) * (i + 1 - 1)) *
              ((1 - qX ^ (2 * (i + 1))) * invQPochMon 1 2 2 (i + 1)) := by ring
        _ = (- PowerSeries.C ((-1 : ℤ) ^ i)) * (qX ^ (2 * i) * qX ^ (i * (i - 1))) *
              invQPochMon 1 2 2 i := by rw [hinv, hsign, hexp, pow_add]
        _ = -(qX ^ (2 * i) * (PowerSeries.C ((-1 : ℤ) ^ i) * qX ^ (i * (i - 1)) *
              invQPochMon 1 2 2 i)) := by ring
    calc
      f (i + 1) = (f (i + 1) - f' (i + 1)) + f' (i + 1) := by ring
      _ = -f' i + f' (i + 1) := by rw [hdiff]
      _ = f' (i + 1) - f' i := by ring
  have hg_rec : ∀ j : ℕ, g (j + 1) = g' (j + 1) + g' j := by
    intro j
    dsimp only [g, g']
    have hinv : (1 - qX ^ (2 * (j + 1))) * invQPochMon 1 2 2 (j + 1) = invQPochMon 1 2 2 j := by
      unfold invQPochMon
      rw [Finset.prod_range_succ]
      have hi : 2 + 2 * j = 2 * (j + 1) := by ring
      rw [hi]
      calc
        (1 - qX ^ (2 * (j + 1))) *
            ((∏ k ∈ Finset.range j, geom 1 (2 + 2 * k)) * geom 1 (2 * (j + 1)))
            = ((1 - qX ^ (2 * (j + 1))) * geom 1 (2 * (j + 1))) *
              ∏ k ∈ Finset.range j, geom 1 (2 + 2 * k) := by ring
        _ = ∏ k ∈ Finset.range j, geom 1 (2 + 2 * k) := by
              rw [one_sub_mul_geom_one _ (by omega), one_mul]
    have hexp : (j + 1) * (j + 1 - 1) = 2 * j + j * (j - 1) := by
      cases j with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hdiff : g (j + 1) - g' (j + 1) = g' j := by
      dsimp only [g, g']
      calc
        qX ^ ((j + 1) * (j + 1 - 1)) * invQPochMon 1 2 2 (j + 1) -
            qX ^ (2 * (j + 1)) * (qX ^ ((j + 1) * (j + 1 - 1)) * invQPochMon 1 2 2 (j + 1))
            = qX ^ ((j + 1) * (j + 1 - 1)) *
              ((1 - qX ^ (2 * (j + 1))) * invQPochMon 1 2 2 (j + 1)) := by ring
        _ = (qX ^ (2 * j) * qX ^ (j * (j - 1))) * invQPochMon 1 2 2 j := by
              rw [hinv, hexp, pow_add]
        _ = qX ^ (2 * j) * (qX ^ (j * (j - 1)) * invQPochMon 1 2 2 j) := by ring
    calc
      g (j + 1) = (g (j + 1) - g' (j + 1)) + g' (j + 1) := by ring
      _ = g' j + g' (j + 1) := by rw [hdiff]
      _ = g' (j + 1) + g' j := by ring
  have hC_rec : ∀ N : ℕ, (1 - qX ^ (2 * (N + 2))) * C (N + 2) = - qX ^ (2 * N) * C N := by
    intro N
    have hfg' : ∀ M : ℕ, ∑ i ∈ Finset.range (M + 1), f' i * g' (M - i) = qX ^ (2 * M) * C M := by
      intro M
      dsimp only [C]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [f', g']
      have hexp : qX ^ (2 * i) * qX ^ (2 * (M - i)) = qX ^ (2 * M) := by
        rw [← pow_add]; congr 1; omega
      calc
        qX ^ (2 * i) * f i * (qX ^ (2 * (M - i)) * g (M - i))
            = (qX ^ (2 * i) * qX ^ (2 * (M - i))) * (f i * g (M - i)) := by ring
        _ = qX ^ (2 * M) * (f i * g (M - i)) := by rw [hexp]
    have hsplit_any : ∀ (A B : ℕ → PS),
        ∑ i ∈ Finset.range (N + 3), A i * B (N + 2 - i) =
          A 0 * B (N + 2) + (∑ i ∈ Finset.range (N + 1), A (i + 1) * B (N + 1 - i)) +
            A (N + 2) * B 0 := by
      intro A B
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hsub : ∀ i : ℕ, N + 2 - (i + 1) = N + 1 - i := fun i => by omega
      simp only [Nat.sub_self, Nat.sub_zero, hsub]
      ring
    have hC_split : C (N + 2) =
        f 0 * g (N + 2) + (∑ i ∈ Finset.range (N + 1), f (i + 1) * g (N + 1 - i)) +
          f (N + 2) * g 0 := hsplit_any f g
    have hmid : ∑ i ∈ Finset.range (N + 1), f (i + 1) * g (N + 1 - i) =
        (∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N + 1 - i)) +
        (∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N - i)) -
        (∑ i ∈ Finset.range (N + 1), f' i * g' (N + 1 - i)) -
        (∑ i ∈ Finset.range (N + 1), f' i * g' (N - i)) := by
      have hterm : ∀ i ∈ Finset.range (N + 1),
          f (i + 1) * g (N + 1 - i) =
            f' (i + 1) * g' (N + 1 - i) + f' (i + 1) * g' (N - i) -
            f' i * g' (N + 1 - i) - f' i * g' (N - i) := by
        intro i hi
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : N + 1 - i = (N - i) + 1 := by omega
        rw [hf_rec i, hsub, hg_rec (N - i)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
    have hf0 : f 0 = f' 0 := by simp [f, f']
    have hg0 : g 0 = g' 0 := by simp [g, g']
    have hS1 : f' 0 * g' (N + 2) + (∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N + 1 - i)) +
        f' (N + 2) * g' 0 = qX ^ (2 * (N + 2)) * C (N + 2) := by
      rw [← hfg' (N + 2)]
      exact (hsplit_any f' g').symm
    have hS2 : f' 0 * g' (N + 1) + ∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N - i) =
        (∑ i ∈ Finset.range (N + 1), f' i * g' (N + 1 - i)) + f' (N + 1) * g' 0 := by
      have hL : ∑ i ∈ Finset.range (N + 2), f' i * g' (N + 1 - i) =
          f' 0 * g' (N + 1) + ∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N - i) := by
        rw [Finset.sum_range_succ']
        have hsub : ∀ i : ℕ, N + 1 - (i + 1) = N - i := fun i => by omega
        simp only [Nat.sub_zero, hsub]
        ring
      have hR : ∑ i ∈ Finset.range (N + 2), f' i * g' (N + 1 - i) =
          (∑ i ∈ Finset.range (N + 1), f' i * g' (N + 1 - i)) + f' (N + 1) * g' 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self]
      rw [← hL, hR]
    have hgN2 : g (N + 2) = g' (N + 2) + g' (N + 1) := hg_rec (N + 1)
    have hfN2 : f (N + 2) = f' (N + 2) - f' (N + 1) := hf_rec (N + 1)
    have hC_eq : C (N + 2) = qX ^ (2 * (N + 2)) * C (N + 2) - qX ^ (2 * N) * C N := by
      calc
        C (N + 2)
            = f' 0 * (g' (N + 2) + g' (N + 1)) +
                ((∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N + 1 - i)) +
                  (∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N - i)) -
                  (∑ i ∈ Finset.range (N + 1), f' i * g' (N + 1 - i)) -
                  ∑ i ∈ Finset.range (N + 1), f' i * g' (N - i)) +
                (f' (N + 2) - f' (N + 1)) * g' 0 := by
              rw [hC_split, hf0, hg0, hgN2, hfN2, hmid]
        _ = (f' 0 * g' (N + 2) + (∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N + 1 - i)) +
                f' (N + 2) * g' 0) +
              ((f' 0 * g' (N + 1) + ∑ i ∈ Finset.range (N + 1), f' (i + 1) * g' (N - i)) -
                ((∑ i ∈ Finset.range (N + 1), f' i * g' (N + 1 - i)) + f' (N + 1) * g' 0)) -
              ∑ i ∈ Finset.range (N + 1), f' i * g' (N - i) := by ring
        _ = qX ^ (2 * (N + 2)) * C (N + 2) - qX ^ (2 * N) * C N := by
              rw [hS1, hS2, sub_self, add_zero, hfg' N]
    calc
      (1 - qX ^ (2 * (N + 2))) * C (N + 2)
          = C (N + 2) - qX ^ (2 * (N + 2)) * C (N + 2) := by ring
      _ = (qX ^ (2 * (N + 2)) * C (N + 2) - qX ^ (2 * N) * C N) - qX ^ (2 * (N + 2)) * C (N + 2) :=
            congrArg (fun x => x - qX ^ (2 * (N + 2)) * C (N + 2)) hC_eq
      _ = - qX ^ (2 * N) * C N := by ring
  have hC_even : ∀ k : ℕ,
      C (2 * k) = PowerSeries.C ((-1 : ℤ) ^ k) * qX ^ (2 * k * (k - 1)) * invQPochMon 1 4 4 k := by
    intro k
    induction k with
    | zero => simp [C, f, g, invQPochMon]
    | succ k ih =>
      have hrec := hC_rec (2 * k)
      have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
      have h4k : 2 * (2 * k + 2) = 4 * (k + 1) := by ring
      rw [h2k]
      rw [h4k] at hrec
      have hmul : C (2 * k + 2) = geom 1 (4 * (k + 1)) * (- qX ^ (2 * (2 * k)) * C (2 * k)) := by
        calc
          C (2 * k + 2) = ((1 - qX ^ (4 * (k + 1))) * geom 1 (4 * (k + 1))) * C (2 * k + 2) := by
            rw [one_sub_mul_geom_one _ (by omega), one_mul]
          _ = geom 1 (4 * (k + 1)) * ((1 - qX ^ (4 * (k + 1))) * C (2 * k + 2)) := by ring
          _ = geom 1 (4 * (k + 1)) * (- qX ^ (2 * (2 * k)) * C (2 * k)) := by rw [hrec]
      rw [hmul, ih]
      have hinv_succ : invQPochMon 1 4 4 (k + 1) = invQPochMon 1 4 4 k * geom 1 (4 * (k + 1)) := by
        unfold invQPochMon
        rw [Finset.prod_range_succ]
        congr 1
        have : 4 + 4 * k = 4 * (k + 1) := by ring
        rw [this]
      have hexp : (2 * k + 2) * (k + 1 - 1) = 2 * (2 * k) + 2 * k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ r => simp only [Nat.add_sub_cancel]; ring
      have hsign : PowerSeries.C ((-1 : ℤ) ^ (k + 1)) = - PowerSeries.C ((-1 : ℤ) ^ k) := by
        rw [pow_succ, mul_neg_one, map_neg]
      rw [hinv_succ, hsign, hexp, pow_add]; ring
  have hmul_P := congrArg (fun x => qPoch (qX ^ 2) 2 (2 * m) * x) (hC_even m)
  have hRHS : qPoch (qX ^ 2) 2 (2 * m) *
      (PowerSeries.C ((-1 : ℤ) ^ m) * qX ^ (2 * m * (m - 1)) * invQPochMon 1 4 4 m) =
      PowerSeries.C ((-1 : ℤ) ^ m) * qX ^ (2 * m * (m - 1)) * qPoch (qX ^ 2) 4 m := by
    have hinv4 : qPoch (qX ^ 4) 4 m * invQPochMon 1 4 4 m = 1 := by
      have h := qPoch_mul_invQPochMon 1 4 4 m (by omega)
      rwa [map_one, one_mul] at h
    calc
      qPoch (qX ^ 2) 2 (2 * m) *
          (PowerSeries.C ((-1 : ℤ) ^ m) * qX ^ (2 * m * (m - 1)) * invQPochMon 1 4 4 m)
          = PowerSeries.C ((-1 : ℤ) ^ m) * qX ^ (2 * m * (m - 1)) * qPoch (qX ^ 2) 4 m *
            (qPoch (qX ^ 4) 4 m * invQPochMon 1 4 4 m) := by rw [qPoch_two_even_split]; ring
      _ = PowerSeries.C ((-1 : ℤ) ^ m) * qX ^ (2 * m * (m - 1)) * qPoch (qX ^ 2) 4 m := by
            rw [hinv4, mul_one]
  have hLHS : qPoch (qX ^ 2) 2 (2 * m) * C (2 * m) =
      PowerSeries.C ((-1 : ℤ) ^ m) * qX ^ (2 * m * (m - 1)) *
        (qBinom 2 (2 * m) m +
          ∑ j ∈ Finset.range m,
            2 * PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (2 * (j + 1) ^ 2) *
              qBinom 2 (2 * m) (m + (j + 1))) := by
    dsimp only [C]
    rw [Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (2 * m + 1),
        qPoch (qX ^ 2) 2 (2 * m) * (f i * g (2 * m - i)) =
          PowerSeries.C ((-1 : ℤ) ^ i) * qX ^ (i * (i - 1) + (2 * m - i) * (2 * m - i - 1)) *
            qBinom 2 (2 * m) i := by
      intro i hi
      have hi2m : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hinv : ∀ r, qPoch (qX ^ 2) 2 r * invQPochMon 1 2 2 r = 1 := fun r => by
        have h := qPoch_mul_invQPochMon 1 2 2 r (by omega)
        rwa [map_one, one_mul] at h
      dsimp only [f, g]
      rw [← qBinom_mul_qPoch 2 (2 * m) i hi2m, pow_add]
      calc
        qBinom 2 (2 * m) i * qPoch (qX ^ 2) 2 i * qPoch (qX ^ 2) 2 (2 * m - i) *
            (PowerSeries.C ((-1 : ℤ) ^ i) * qX ^ (i * (i - 1)) * invQPochMon 1 2 2 i *
              (qX ^ ((2 * m - i) * (2 * m - i - 1)) * invQPochMon 1 2 2 (2 * m - i)))
            = PowerSeries.C ((-1 : ℤ) ^ i) *
              (qX ^ (i * (i - 1)) * qX ^ ((2 * m - i) * (2 * m - i - 1))) * qBinom 2 (2 * m) i *
              (qPoch (qX ^ 2) 2 i * invQPochMon 1 2 2 i) *
              (qPoch (qX ^ 2) 2 (2 * m - i) * invQPochMon 1 2 2 (2 * m - i)) := by ring
        _ = PowerSeries.C ((-1 : ℤ) ^ i) *
              (qX ^ (i * (i - 1)) * qX ^ ((2 * m - i) * (2 * m - i - 1))) * qBinom 2 (2 * m) i := by
              rw [hinv, hinv, mul_one, mul_one]
    rw [Finset.sum_congr rfl hterm, sum_range_two_mul_add_one m]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · have h2mm : 2 * m - m = m := by omega
      rw [h2mm]
      have : m * (m - 1) + m * (m - 1) = 2 * m * (m - 1) := by ring
      rw [this]
    · apply Finset.sum_congr rfl
      intro j hj
      have hj1 : j + 1 ≤ m := Finset.mem_range.mp hj
      have hsub1 : 2 * m - (m + (j + 1)) = m - (j + 1) := by omega
      have hsub2 : 2 * m - (m - (j + 1)) = m + (j + 1) := by omega
      have hsym : qBinom 2 (2 * m) (m - (j + 1)) = qBinom 2 (2 * m) (m + (j + 1)) := by
        have := qBinom_symm (step := 2) (by omega) (n := 2 * m) (k := m + (j + 1)) (by omega)
        rwa [hsub1] at this
      have hexp : (m + (j + 1)) * (m + (j + 1) - 1) + (m - (j + 1)) * (m - (j + 1) - 1) =
          2 * m * (m - 1) + 2 * (j + 1) ^ 2 := by
        have hm1 : 1 ≤ m := by omega
        by_cases hEq : j + 1 = m
        · rw [hEq]; simp only [Nat.sub_self, zero_mul, add_zero]
          have hmm1 : 1 ≤ m + m := by omega
          zify [hm1, hmm1]
          ring
        · have hsub1' : 1 ≤ m - (j + 1) := by omega
          have hadd1 : 1 ≤ m + (j + 1) := by omega
          zify [hm1, hj1, hsub1', hadd1]
          ring
      have hsign1 : (-1 : ℤ) ^ (m + (j + 1)) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (j + 1) := pow_add _ _ _
      have hsign2 : (-1 : ℤ) ^ (m - (j + 1)) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (j + 1) := by
        have h1 : (-1 : ℤ) ^ (m - (j + 1)) * (-1 : ℤ) ^ (j + 1) = (-1 : ℤ) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hj1]
        have hsq : (-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (j + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℤ) ^ (m - (j + 1))
              = (-1 : ℤ) ^ (m - (j + 1)) * ((-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (j + 1)) := by
                rw [hsq, mul_one]
          _ = ((-1 : ℤ) ^ (m - (j + 1)) * (-1 : ℤ) ^ (j + 1)) * (-1 : ℤ) ^ (j + 1) := by ring
          _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (j + 1) := by rw [h1]
      rw [hsub1, hsub2, hsym, add_comm ((m - (j + 1)) * _), hexp, hsign1, hsign2, map_mul, pow_add]
      ring
  rw [hLHS, hRHS] at hmul_P
  have hsm : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [mul_assoc (PowerSeries.C ((-1 : ℤ) ^ m)), mul_assoc (PowerSeries.C ((-1 : ℤ) ^ m))] at hmul_P
  have h1 := mul_C_sign_cancel hsm hmul_P
  exact mul_X_pow_cancel h1

/-- Sign `(-1)^{T(r)}` for integer `r`, where `T(r) = r(r+1)/2`. -/
def triSign (r : ℤ) : ℤ :=
  if (r * (r + 1) / 2) % 2 = 0 then 1 else -1

/-- Pentagonal exponent `r(3r+1)/2` as a natural number (always nonnegative for `r : ℤ`). -/
def pentExp (r : ℤ) : ℕ :=
  (r * (3 * r + 1) / 2).toNat

lemma two_dvd_mul_succ_int (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (r + 1), ?_⟩; rw [hk]; ring
  · refine ⟨r * (k + 1), ?_⟩; rw [hk]; ring

lemma two_dvd_pent_int (r : ℤ) : 2 ∣ r * (3 * r + 1) := by
  rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (3 * r + 1), ?_⟩; rw [hk]; ring
  · refine ⟨r * (3 * k + 2), ?_⟩; rw [hk]; ring

lemma pent_nonneg (r : ℤ) : 0 ≤ r * (3 * r + 1) := by
  by_cases hr : 0 ≤ r
  · nlinarith
  · have : r ≤ -1 := by omega
    nlinarith

lemma triSign_one_sub (r : ℤ) : triSign (1 - r) = - triSign r := by
  unfold triSign
  rcases two_dvd_mul_succ_int r with ⟨a, ha⟩
  rcases two_dvd_mul_succ_int (1 - r) with ⟨b, hb⟩
  have h1 : r * (r + 1) / 2 = a := by rw [ha, Int.mul_ediv_cancel_left _ (by omega)]
  have h2 : (1 - r) * (1 - r + 1) / 2 = b := by rw [hb, Int.mul_ediv_cancel_left _ (by omega)]
  rw [h1, h2]
  have hdiff : 2 * a - 2 * b = 2 * (2 * r - 1) := by linarith
  have hab : a - b = 2 * r - 1 := by omega
  split_ifs <;> omega

lemma triSign_neg_sub_one (u : ℤ) : triSign (-1 - u) = triSign u := by
  unfold triSign
  have : (-1 - u) * (-1 - u + 1) = u * (u + 1) := by ring
  rw [this]

/-- Finite Bailey Pair 2:
`sum_{r = -m}^m (-1)^{T(r)} q^{r(3r+1)/2} qBinomZ 2 (2m) (m + r) = (-q; q^2)_m`. -/
theorem bailey_pair_2 (m : ℕ) :
    ∑ r ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      PowerSeries.C (triSign r) * qX ^ (pentExp r) * qBinomZ 2 (2 * m) ((m : ℤ) + r) =
    qPoch (-qX) 2 m := by
  induction m with
  | zero =>
    simp [triSign, pentExp, qBinomZ, qBinom, qPoch]
  | succ m ih =>
    let F : ℕ → PS := fun k =>
      ∑ r ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        PowerSeries.C (triSign r) * qX ^ (pentExp r) * qBinomZ 2 (2 * k) ((k : ℤ) + r)
    change F (m + 1) = qPoch (-qX) 2 (m + 1)
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    have hsplit : F (m + 1) =
        (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qBinomZ 2 (2 * m + 1) (((m + 1 : ℕ) : ℤ) + r)) +
        (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qX ^ (2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + r)).toNat) *
            qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)) := by
      dsimp only [F]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [h2m, qBinomZ_pascal 2 (2 * m + 1) (((m + 1 : ℕ) : ℤ) + r)]
      push_cast
      ring
    have hB_zero :
        (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qX ^ (2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + r)).toNat) *
            qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)) = 0 := by
      let Bterm : ℤ → PS := fun r =>
        PowerSeries.C (triSign r) * qX ^ (pentExp r) *
          qX ^ (2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + r)).toNat) *
          qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)
      have hcut : ∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ), Bterm r =
          ∑ r ∈ Finset.Icc (-(m : ℤ)) ((m + 1 : ℕ) : ℤ), Bterm r := by
        symm
        apply Finset.sum_subset
        · intro r hr
          simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro r hr hnot
          simp only [Finset.mem_Icc] at hr hnot
          have hr_eq : r = -((m + 1 : ℕ) : ℤ) := by omega
          dsimp only [Bterm]
          rw [hr_eq, qBinomZ_of_neg _ _ (by omega), mul_zero]
      rw [hcut]
      have hinv : ∑ r ∈ Finset.Icc (-(m : ℤ)) ((m + 1 : ℕ) : ℤ), Bterm r =
          ∑ r ∈ Finset.Icc (-(m : ℤ)) ((m + 1 : ℕ) : ℤ), Bterm (1 - r) := by
        apply Finset.sum_nbij (fun r => 1 - r)
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro r1 _ r2 _ h; dsimp only at h; omega
        · intro r hr
          refine ⟨1 - r, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
        · intro r _; congr 1; omega
      have hneg : ∀ r ∈ Finset.Icc (-(m : ℤ)) ((m + 1 : ℕ) : ℤ), Bterm (1 - r) = - Bterm r := by
        intro r hr
        simp only [Finset.mem_Icc] at hr
        dsimp only [Bterm]
        rw [triSign_one_sub, map_neg]
        have hqb : qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + (1 - r)) - 1) =
            qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1) := by
          have h := qBinomZ_symm (step := 2) (by omega) (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)
          have hidx : ((2 * m + 1 : ℕ) : ℤ) - ((((m + 1 : ℕ) : ℤ) + r) - 1) =
              (((m + 1 : ℕ) : ℤ) + (1 - r)) - 1 := by omega
          rwa [hidx] at h
        have hexp : pentExp (1 - r) +
            2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + (1 - r))).toNat =
            pentExp r +
            2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + r)).toNat := by
          unfold pentExp
          rcases two_dvd_pent_int r with ⟨a, ha⟩
          rcases two_dvd_pent_int (1 - r) with ⟨b, hb⟩
          have ha0 : 0 ≤ a := by have := pent_nonneg r; linarith
          have hb0 : 0 ≤ b := by have := pent_nonneg (1 - r); linarith
          have h1 : r * (3 * r + 1) / 2 = a := by rw [ha, Int.mul_ediv_cancel_left _ (by omega)]
          have h2 : (1 - r) * (3 * (1 - r) + 1) / 2 = b := by
            rw [hb, Int.mul_ediv_cancel_left _ (by omega)]
          rw [h1, h2]
          have hba : 2 * b - 2 * a = 2 * (2 - 4 * r) := by linarith
          omega
        rw [hqb]
        calc
          -PowerSeries.C (triSign r) * qX ^ pentExp (1 - r) *
              qX ^ (2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + (1 - r))).toNat) *
              qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)
              = -(PowerSeries.C (triSign r) *
                qX ^ (pentExp (1 - r) +
                  2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + (1 - r))).toNat) *
                qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)) := by
                rw [pow_add]; ring
          _ = -(PowerSeries.C (triSign r) *
                qX ^ (pentExp r +
                  2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + r)).toNat) *
                qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)) := by rw [hexp]
          _ = -(PowerSeries.C (triSign r) * qX ^ pentExp r *
                qX ^ (2 * ((2 * m + 1 + 1 : ℤ) - (((m + 1 : ℕ) : ℤ) + r)).toNat) *
                qBinomZ 2 (2 * m + 1) ((((m + 1 : ℕ) : ℤ) + r) - 1)) := by
                rw [pow_add]; ring
      rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hinv
      apply PowerSeries.ext; intro d
      have hd := congrArg (PowerSeries.coeff d) hinv
      rw [map_neg] at hd
      rw [map_zero]
      linarith
    rw [hsplit, hB_zero, add_zero]
    have hA_split :
        (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qBinomZ 2 (2 * m + 1) (((m + 1 : ℕ) : ℤ) + r)) =
        (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qX ^ (2 * ((((m + 1 : ℕ) : ℤ) + r)).toNat) *
            qBinomZ 2 (2 * m) (((m + 1 : ℕ) : ℤ) + r)) +
        (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qBinomZ 2 (2 * m) ((((m + 1 : ℕ) : ℤ) + r) - 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [qBinomZ_pascal_alt (step := 2) (by omega) (2 * m) (((m + 1 : ℕ) : ℤ) + r)]
      ring
    have hA1 : (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
        PowerSeries.C (triSign r) * qX ^ (pentExp r) *
          qBinomZ 2 (2 * m) ((((m + 1 : ℕ) : ℤ) + r) - 1)) = F m := by
      symm
      dsimp only [F]
      apply Finset.sum_subset_zero_on_sdiff
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r hr
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hr
        by_cases hlow : r < -(m : ℤ)
        · rw [qBinomZ_of_neg _ _ (by omega), mul_zero]
        · rw [qBinomZ_of_gt _ _ (by omega), mul_zero]
      · intro r _
        have : (((m + 1 : ℕ) : ℤ) + r) - 1 = (m : ℤ) + r := by omega
        rw [this]
    have hA2 : (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
        PowerSeries.C (triSign r) * qX ^ (pentExp r) *
          qX ^ (2 * ((((m + 1 : ℕ) : ℤ) + r)).toNat) *
          qBinomZ 2 (2 * m) (((m + 1 : ℕ) : ℤ) + r)) = qX ^ (2 * m + 1) * F m := by
      have hcut : (∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          PowerSeries.C (triSign r) * qX ^ (pentExp r) *
            qX ^ (2 * ((((m + 1 : ℕ) : ℤ) + r)).toNat) *
            qBinomZ 2 (2 * m) (((m + 1 : ℕ) : ℤ) + r)) =
          ∑ r ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m : ℤ) - 1),
            PowerSeries.C (triSign r) * qX ^ (pentExp r) *
              qX ^ (2 * ((((m + 1 : ℕ) : ℤ) + r)).toNat) *
              qBinomZ 2 (2 * m) (((m + 1 : ℕ) : ℤ) + r) := by
        symm
        apply Finset.sum_subset
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro r hr hnot
          simp only [Finset.mem_Icc] at hr hnot
          rw [qBinomZ_of_gt _ _ (by omega), mul_zero]
      rw [hcut]
      dsimp only [F]
      rw [Finset.mul_sum]
      apply Finset.sum_nbij (fun r => -1 - r)
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r1 _ r2 _ h; dsimp only at h; omega
      · intro u hu
        refine ⟨-1 - u, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc] at hu ⊢; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        let u : ℤ := -1 - r
        have hru : r = -1 - u := by omega
        have hsign : triSign r = triSign u := by rw [hru, triSign_neg_sub_one]
        have hqb : qBinomZ 2 (2 * m) (((m + 1 : ℕ) : ℤ) + r) =
            qBinomZ 2 (2 * m) ((m : ℤ) + u) := by
          have h := qBinomZ_symm (step := 2) (by omega) (2 * m) ((m : ℤ) + u)
          have hidx : ((2 * m : ℕ) : ℤ) - ((m : ℤ) + u) = ((m + 1 : ℕ) : ℤ) + r := by omega
          rwa [hidx] at h
        have hexp : pentExp r + 2 * ((((m + 1 : ℕ) : ℤ) + r)).toNat =
            (2 * m + 1) + pentExp u := by
          unfold pentExp
          rcases two_dvd_pent_int r with ⟨a, ha⟩
          rcases two_dvd_pent_int u with ⟨b, hb⟩
          have ha0 : 0 ≤ a := by have := pent_nonneg r; linarith
          have hb0 : 0 ≤ b := by have := pent_nonneg u; linarith
          have h1 : r * (3 * r + 1) / 2 = a := by rw [ha, Int.mul_ediv_cancel_left _ (by omega)]
          have h2 : u * (3 * u + 1) / 2 = b := by rw [hb, Int.mul_ediv_cancel_left _ (by omega)]
          rw [h1, h2]
          have hdiff : 2 * a - 2 * b = 2 * (2 * u + 1) := by
            have : r = -1 - u := hru
            rw [this] at ha
            linarith
          omega
        change PowerSeries.C (triSign r) * qX ^ pentExp r *
            qX ^ (2 * (((m + 1 : ℕ) : ℤ) + r).toNat) *
            qBinomZ 2 (2 * m) (((m + 1 : ℕ) : ℤ) + r) =
          qX ^ (2 * m + 1) * (PowerSeries.C (triSign u) * qX ^ pentExp u *
            qBinomZ 2 (2 * m) ((m : ℤ) + u))
        rw [hsign, hqb]
        calc
          PowerSeries.C (triSign u) * qX ^ pentExp r *
              qX ^ (2 * (((m + 1 : ℕ) : ℤ) + r).toNat) * qBinomZ 2 (2 * m) ((m : ℤ) + u)
              = PowerSeries.C (triSign u) *
                qX ^ (pentExp r + 2 * (((m + 1 : ℕ) : ℤ) + r).toNat) *
                qBinomZ 2 (2 * m) ((m : ℤ) + u) := by rw [pow_add]; ring
          _ = PowerSeries.C (triSign u) * qX ^ ((2 * m + 1) + pentExp u) *
                qBinomZ 2 (2 * m) ((m : ℤ) + u) := by rw [hexp]
          _ = qX ^ (2 * m + 1) * (PowerSeries.C (triSign u) * qX ^ pentExp u *
                qBinomZ 2 (2 * m) ((m : ℤ) + u)) := by rw [pow_add]; ring
    rw [hA_split, hA1, hA2]
    have hFm : F m = qPoch (-qX) 2 m := ih
    rw [hFm]
    unfold qPoch
    rw [Finset.prod_range_succ]
    have hpow : -qX * qX ^ (2 * m) = -(qX ^ (2 * m + 1)) := by
      rw [neg_mul, pow_succ']
    rw [hpow, sub_neg_eq_add]; ring

end Tripod
