import Tripod.Series

open scoped BigOperators

namespace Tripod

/-! Finite `q`-binomial coefficients and finite `q`-binomial theorem -/

noncomputable def qBinom (step : ℕ) : ℕ → ℕ → PS
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom step n (k + 1) + qX ^ (step * (n - k)) * qBinom step n k

lemma qBinom_zero_right (step n : ℕ) : qBinom step n 0 = 1 := by
  cases n <;> rfl

lemma qBinom_eq_zero_of_gt (step : ℕ) : ∀ n k, n < k → qBinom step n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom, ih (k + 1) (by omega), ih k (by omega), mul_zero, add_zero]

lemma qBinom_self (step : ℕ) : ∀ n, qBinom step n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinom, qBinom_eq_zero_of_gt step n (n + 1) (Nat.lt_succ_self n),
      Nat.sub_self, mul_zero, pow_zero, one_mul, zero_add, ih]

lemma qBinom_mul_qPoch (step : ℕ) :
    ∀ n k, k ≤ n →
      qBinom step n k * qPoch (qX ^ step) step k * qPoch (qX ^ step) step (n - k) =
        qPoch (qX ^ step) step n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qBinom, qPoch]
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp [qBinom, qPoch]
    | succ k =>
      simp only [qBinom, Nat.succ_sub_succ_eq_sub]
      by_cases hkn : k = n
      · subst hkn
        simp [qBinom_eq_zero_of_gt step k (k + 1) (Nat.lt_succ_self k), qBinom_self, qPoch]
      · have hk1 : k + 1 ≤ n := by omega
        have hkn' : k ≤ n := by omega
        have h1 := ih (k + 1) hk1
        have h2 := ih k hkn'
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hp_nk : qPoch (qX ^ step) step (n - k) =
            qPoch (qX ^ step) step (n - (k + 1)) * (1 - qX ^ (step * (n - k))) := by
          rw [hsub, qPoch, Finset.prod_range_succ, ← pow_add]
          have : step + step * (n - (k + 1)) = step * (n - (k + 1) + 1) := by ring
          rw [this]; rfl
        have hp_k1 : qPoch (qX ^ step) step (k + 1) =
            qPoch (qX ^ step) step k * (1 - qX ^ (step * (k + 1))) := by
          rw [qPoch, Finset.prod_range_succ, ← pow_add]
          have : step + step * k = step * (k + 1) := by ring
          rw [this]; rfl
        have hp_n1 : qPoch (qX ^ step) step (n + 1) =
            qPoch (qX ^ step) step n * (1 - qX ^ (step * (n + 1))) := by
          rw [qPoch, Finset.prod_range_succ, ← pow_add]
          have : step + step * n = step * (n + 1) := by ring
          rw [this]; rfl
        have hexp : qX ^ (step * (n - k)) * qX ^ (step * (k + 1)) = qX ^ (step * (n + 1)) := by
          rw [← pow_add]
          congr 1
          have : (n - k) + (k + 1) = n + 1 := by omega
          calc
            step * (n - k) + step * (k + 1) = step * ((n - k) + (k + 1)) := by ring
            _ = step * (n + 1) := by rw [this]
        calc
          (qBinom step n (k + 1) + qX ^ (step * (n - k)) * qBinom step n k) *
              qPoch (qX ^ step) step (k + 1) * qPoch (qX ^ step) step (n - k)
              = (qBinom step n (k + 1) * qPoch (qX ^ step) step (k + 1) *
                  qPoch (qX ^ step) step (n - (k + 1))) * (1 - qX ^ (step * (n - k))) +
                qX ^ (step * (n - k)) *
                  (qBinom step n k * qPoch (qX ^ step) step k *
                    qPoch (qX ^ step) step (n - k)) * (1 - qX ^ (step * (k + 1))) := by
                conv_lhs => rw [add_mul, add_mul]
                congr 1
                · rw [hp_nk]; ring
                · rw [hp_k1]; ring
          _ = qPoch (qX ^ step) step n * (1 - qX ^ (step * (n - k))) +
                qX ^ (step * (n - k)) * qPoch (qX ^ step) step n *
                  (1 - qX ^ (step * (k + 1))) := by rw [h1, h2]
          _ = qPoch (qX ^ step) step n *
                (1 - qX ^ (step * (n - k)) * qX ^ (step * (k + 1))) := by ring
          _ = qPoch (qX ^ step) step n * (1 - qX ^ (step * (n + 1))) := by rw [hexp]
          _ = qPoch (qX ^ step) step (n + 1) := hp_n1.symm

lemma qBinom_symm {step : ℕ} (hstep : 1 ≤ step) {n k : ℕ} (hk : k ≤ n) :
    qBinom step n (n - k) = qBinom step n k := by
  have hQ0 : PowerSeries.coeff 0 (qX ^ step) = 0 := by
    simp [qX, PowerSeries.coeff_X_pow, show (0 : ℕ) ≠ step by omega]
  have hu : PowerSeries.coeff 0 (qPoch (qX ^ step) step k * qPoch (qX ^ step) step (n - k)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_qPoch _ _ _ hQ0, coeff_zero_qPoch _ _ _ hQ0, one_mul]
  apply mul_left_cancel_unit hu
  have h1 := qBinom_mul_qPoch step n k hk
  have h2 := qBinom_mul_qPoch step n (n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h2
  calc
    qPoch (qX ^ step) step k * qPoch (qX ^ step) step (n - k) * qBinom step n (n - k)
        = qBinom step n (n - k) * qPoch (qX ^ step) step (n - k) * qPoch (qX ^ step) step k := by ring
    _ = qPoch (qX ^ step) step n := h2
    _ = qBinom step n k * qPoch (qX ^ step) step k * qPoch (qX ^ step) step (n - k) := h1.symm
    _ = qPoch (qX ^ step) step k * qPoch (qX ^ step) step (n - k) * qBinom step n k := by ring

lemma qBinom_pascal_alt {step : ℕ} (hstep : 1 ≤ step) (n k : ℕ) :
    qBinom step (n + 1) (k + 1) =
      qX ^ (step * (k + 1)) * qBinom step n (k + 1) + qBinom step n k := by
  by_cases hkn : k ≤ n
  · by_cases hkeq : k = n
    · subst hkeq
      simp [qBinom_self, qBinom_eq_zero_of_gt step k (k + 1) (Nat.lt_succ_self k)]
    · have hk1 : k + 1 ≤ n := by omega
      have hsym1 := qBinom_symm hstep (show k + 1 ≤ n + 1 by omega)
      have hsym2 := qBinom_symm hstep hk1
      have hsym3 := qBinom_symm hstep hkn
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      rw [← hsym1, hsub, qBinom]
      have hsub2 : n - (n - (k + 1)) = k + 1 := by omega
      have hsub3 : n - (k + 1) + 1 = n - k := by omega
      rw [hsub2, hsub3, hsym3, hsym2, add_comm]
  · have h1 : qBinom step (n + 1) (k + 1) = 0 := qBinom_eq_zero_of_gt step _ _ (by omega)
    have h2 : qBinom step n (k + 1) = 0 := qBinom_eq_zero_of_gt step _ _ (by omega)
    have h3 : qBinom step n k = 0 := qBinom_eq_zero_of_gt step _ _ (by omega)
    simp [h1, h2, h3]

lemma choose2_succ (r : ℕ) : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
  cases r with
  | zero => rfl
  | succ k =>
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

lemma two_dvd_mul_pred (a : ℕ) : 2 ∣ a * (a - 1) := by
  cases a with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (k + 1), by subst ht; ring⟩
    · exact ⟨(t + 1) * k, by subst ht; ring⟩

lemma choose2_add {N m : ℕ} (hmN : m ≤ N) :
    (N + m) * (N + m - 1) / 2 + N * (N - m) = N * N + N * (N - 1) / 2 + m * (m - 1) / 2 := by
  rcases two_dvd_mul_pred (N + m) with ⟨a, ha⟩
  rcases two_dvd_mul_pred N with ⟨b, hb⟩
  rcases two_dvd_mul_pred m with ⟨c, hc⟩
  have h1 : (N + m) * (N + m - 1) / 2 = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega)]
  have h2 : N * (N - 1) / 2 = b := by rw [hb, Nat.mul_div_cancel_left _ (by omega)]
  have h3 : m * (m - 1) / 2 = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  rw [h1, h2, h3]
  cases m with
  | zero => simp only [add_zero, Nat.sub_zero] at ha hc ⊢; omega
  | succ m =>
    have hN1 : 1 ≤ N := by omega
    have hNm : 1 ≤ N + (m + 1) := by omega
    have hm1 : 1 ≤ m + 1 := by omega
    zify [hmN, hN1, hNm, hm1] at ha hb hc ⊢
    nlinarith

lemma choose2_sub {N m : ℕ} (hmN : m ≤ N) :
    (N - m) * (N - m - 1) / 2 + N * (N + m) = N * N + N * (N - 1) / 2 + m * (m - 1) / 2 + m := by
  rcases two_dvd_mul_pred (N - m) with ⟨a, ha⟩
  rcases two_dvd_mul_pred N with ⟨b, hb⟩
  rcases two_dvd_mul_pred m with ⟨c, hc⟩
  have h1 : (N - m) * (N - m - 1) / 2 = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega)]
  have h2 : N * (N - 1) / 2 = b := by rw [hb, Nat.mul_div_cancel_left _ (by omega)]
  have h3 : m * (m - 1) / 2 = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  rw [h1, h2, h3]
  by_cases hm0 : m = 0
  · subst hm0; simp only [Nat.sub_zero, add_zero] at ha hc ⊢; omega
  · by_cases hEq : m = N
    · subst m
      have hN1 : 1 ≤ N := by omega
      simp only [Nat.sub_self, zero_mul] at ha
      zify [hN1] at ha hb hc ⊢
      nlinarith
    · have hN1 : 1 ≤ N := by omega
      have hNm1 : 1 ≤ N - m := by omega
      have hm1 : 1 ≤ m := by omega
      zify [hmN, hN1, hNm1, hm1] at ha hb hc ⊢
      nlinarith

theorem finite_qbinomial_homog (step : ℕ) (u v : PS) :
    ∀ M : ℕ,
      ∏ j ∈ Finset.range M, (u + v * qX ^ (step * j)) =
        ∑ r ∈ Finset.range (M + 1),
          qX ^ (step * (r * (r - 1) / 2)) * qBinom step M r * u ^ (M - r) * v ^ r := by
  intro M
  induction M with
  | zero => simp [qBinom]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, mul_add]
    have hS1 : (∑ r ∈ Finset.range (M + 1),
        qX ^ (step * (r * (r - 1) / 2)) * qBinom step M r * u ^ (M - r) * v ^ r) * u =
        ∑ r ∈ Finset.range (M + 2),
          qX ^ (step * (r * (r - 1) / 2)) * qBinom step M r * u ^ (M + 1 - r) * v ^ r := by
      rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [qBinom_eq_zero_of_gt step M (M + 1) (Nat.lt_succ_self M)]
      simp only [mul_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : M + 1 - r = (M - r) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hS2 : (∑ r ∈ Finset.range (M + 1),
        qX ^ (step * (r * (r - 1) / 2)) * qBinom step M r * u ^ (M - r) * v ^ r) *
        (v * qX ^ (step * M)) =
        ∑ r ∈ Finset.range (M + 1),
          qX ^ (step * ((r + 1) * r / 2)) * (qX ^ (step * (M - r)) * qBinom step M r) *
            u ^ (M - r) * v ^ (r + 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hexp : step * (r * (r - 1) / 2) + step * M =
          step * ((r + 1) * r / 2) + step * (M - r) := by
        rw [choose2_succ]
        have : r + (M - r) = M := by omega
        calc
          step * (r * (r - 1) / 2) + step * M
              = step * (r * (r - 1) / 2) + step * (r + (M - r)) := by rw [this]
          _ = step * (r * (r - 1) / 2 + r) + step * (M - r) := by ring
      calc
        qX ^ (step * (r * (r - 1) / 2)) * qBinom step M r * u ^ (M - r) * v ^ r *
            (v * qX ^ (step * M))
            = (qX ^ (step * (r * (r - 1) / 2)) * qX ^ (step * M)) * qBinom step M r *
              u ^ (M - r) * (v ^ r * v) := by ring
        _ = qX ^ (step * (r * (r - 1) / 2) + step * M) * qBinom step M r *
              u ^ (M - r) * v ^ (r + 1) := by rw [← pow_add, ← pow_succ]
        _ = qX ^ (step * ((r + 1) * r / 2) + step * (M - r)) * qBinom step M r *
              u ^ (M - r) * v ^ (r + 1) := by rw [hexp]
        _ = qX ^ (step * ((r + 1) * r / 2)) * (qX ^ (step * (M - r)) * qBinom step M r) *
              u ^ (M - r) * v ^ (r + 1) := by rw [pow_add]; ring
    rw [hS1, hS2]
    rw [Finset.sum_range_succ' (fun r => qX ^ (step * (r * (r - 1) / 2)) * qBinom step M r * u ^ (M + 1 - r) * v ^ r)]
    rw [Finset.sum_range_succ' (fun r => qX ^ (step * (r * (r - 1) / 2)) * qBinom step (M + 1) r * u ^ (M + 1 - r) * v ^ r)]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      simp only [qBinom, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      ring
    · simp [qBinom_zero_right]

lemma mul_X_pow_cancel {k : ℕ} {f g : PS} (h : qX ^ k * f = qX ^ k * g) : f = g := by
  apply PowerSeries.ext
  intro d
  have hd := congrArg (PowerSeries.coeff (d + k)) h
  simpa [qX, PowerSeries.coeff_X_pow_mul] using hd

lemma mul_C_sign_cancel {s : ℤ} (hs : s * s = 1) {f g : PS}
    (h : PowerSeries.C s * f = PowerSeries.C s * g) : f = g := by
  have h2 := congrArg (fun x => PowerSeries.C s * x) h
  rw [← mul_assoc, ← mul_assoc, ← map_mul, hs, map_one, one_mul, one_mul] at h2
  exact h2

lemma sum_range_two_mul_add_one (N : ℕ) (f : ℕ → PS) :
    ∑ r ∈ Finset.range (2 * N + 1), f r =
      f N + ∑ j ∈ Finset.range N, (f (N + (j + 1)) + f (N - (j + 1))) := by
  have h2 : 2 * N + 1 = N + (N + 1) := by omega
  rw [h2, Finset.sum_range_add, Finset.sum_range_succ']
  have href : ∑ r ∈ Finset.range N, f r = ∑ j ∈ Finset.range N, f (N - (j + 1)) := by
    have hr := Finset.sum_range_reflect f N
    rw [← hr]
    apply Finset.sum_congr rfl
    intro j _
    congr 1; omega
  rw [href, Finset.sum_add_distrib]
  simp only [add_zero]
  ring

/-- Finite Jacobi triple product in `PowerSeries ℤ` with `z * w = X^step` and `z = C s * X^c1`, `s^2 = 1`. -/
lemma finite_jacobi_triple {step c1 c2 : ℕ} (hstep : 1 ≤ step) (hc : c1 + c2 = step)
    {s : ℤ} (hs : s * s = 1) (N : ℕ) :
    let z : PS := PowerSeries.C s * qX ^ c1
    let w : PS := PowerSeries.C s * qX ^ c2
    (∏ j ∈ Finset.range N, (1 + z * qX ^ (step * j))) *
      (∏ j ∈ Finset.range N, (1 + w * qX ^ (step * j))) =
      qBinom step (2 * N) N +
        ∑ j ∈ Finset.range N,
          qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) *
            (z ^ (j + 1) + w ^ (j + 1)) := by
  intro z w
  have hzw : z * w = qX ^ step := by
    dsimp only [z, w]
    calc
      PowerSeries.C s * qX ^ c1 * (PowerSeries.C s * qX ^ c2)
          = PowerSeries.C (s * s) * (qX ^ c1 * qX ^ c2) := by rw [map_mul]; ring
      _ = qX ^ (c1 + c2) := by rw [hs, map_one, one_mul, ← pow_add]
      _ = qX ^ step := by rw [hc]
  have hpow_z : ∀ k, z ^ k = PowerSeries.C (s ^ k) * qX ^ (c1 * k) := by
    intro k
    dsimp only [z]
    rw [mul_pow, ← map_pow, ← pow_mul]
  have hsN : s ^ N * s ^ N = 1 := by
    rw [← mul_pow, hs, one_pow]
  apply mul_C_sign_cancel hsN
  apply mul_X_pow_cancel (k := c1 * N + step * (N * N + N * (N - 1) / 2))
  have hfac : qX ^ (c1 * N + step * (N * N + N * (N - 1) / 2)) * PowerSeries.C (s ^ N) =
      z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2)) := by
    rw [hpow_z, pow_add]; ring
  rw [← mul_assoc, ← mul_assoc, hfac]
  have hLHS :
      z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2)) *
        ((∏ j ∈ Finset.range N, (1 + z * qX ^ (step * j))) *
          (∏ j ∈ Finset.range N, (1 + w * qX ^ (step * j)))) =
      ∏ k ∈ Finset.range (2 * N), (qX ^ (step * N) + z * qX ^ (step * k)) := by
    have hsplit : (∏ k ∈ Finset.range (2 * N), (qX ^ (step * N) + z * qX ^ (step * k))) =
        (∏ k ∈ Finset.range N, (qX ^ (step * N) + z * qX ^ (step * k))) *
        (∏ j ∈ Finset.range N, (qX ^ (step * N) + z * qX ^ (step * (N + j)))) := by
      have h2 : 2 * N = N + N := by omega
      rw [h2, Finset.prod_range_add]
    rw [hsplit]
    have hpart2 : (∏ j ∈ Finset.range N, (qX ^ (step * N) + z * qX ^ (step * (N + j)))) =
        qX ^ (step * (N * N)) * ∏ j ∈ Finset.range N, (1 + z * qX ^ (step * j)) := by
      have h1 : ∀ j ∈ Finset.range N,
          qX ^ (step * N) + z * qX ^ (step * (N + j)) =
            qX ^ (step * N) * (1 + z * qX ^ (step * j)) := by
        intro j _
        conv_rhs => rw [mul_add, mul_one, mul_left_comm, ← pow_add]
        congr 2; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul]
      congr 1; ring
    have hpart1 : (∏ k ∈ Finset.range N, (qX ^ (step * N) + z * qX ^ (step * k))) =
        z ^ N * qX ^ (step * (N * (N - 1) / 2)) *
          ∏ j ∈ Finset.range N, (1 + w * qX ^ (step * j)) := by
      have h1 : ∀ k ∈ Finset.range N,
          qX ^ (step * N) + z * qX ^ (step * k) =
            (z * qX ^ (step * k)) * (1 + w * qX ^ (step * (N - 1 - k))) := by
        intro k hk
        have hk' : k < N := Finset.mem_range.mp hk
        rw [mul_add, mul_one]
        have hterm : z * qX ^ (step * k) * (w * qX ^ (step * (N - 1 - k))) = qX ^ (step * N) := by
          calc
            z * qX ^ (step * k) * (w * qX ^ (step * (N - 1 - k)))
                = (z * w) * (qX ^ (step * k) * qX ^ (step * (N - 1 - k))) := by ring
            _ = qX ^ step * qX ^ (step * k + step * (N - 1 - k)) := by rw [hzw, ← pow_add]
            _ = qX ^ (step + (step * k + step * (N - 1 - k))) := by rw [← pow_add]
            _ = qX ^ (step * N) := by
                congr 1
                have : 1 + k + (N - 1 - k) = N := by omega
                calc
                  step + (step * k + step * (N - 1 - k)) = step * (1 + k + (N - 1 - k)) := by ring
                  _ = step * N := by rw [this]
        rw [hterm, add_comm]
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
      have hfront : (∏ k ∈ Finset.range N, (z * qX ^ (step * k))) =
          z ^ N * qX ^ (step * (N * (N - 1) / 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
        congr 1
        have hsum : ∑ k ∈ Finset.range N, step * k = step * (N * (N - 1) / 2) := by
          rw [← Finset.mul_sum]
          congr 1
          have htri : ∀ M : ℕ, ∑ k ∈ Finset.range M, k = M * (M - 1) / 2 := by
            intro M
            induction M with
            | zero => rfl
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel, choose2_succ]
          exact htri N
        rw [hsum]
      have hrev : (∏ k ∈ Finset.range N, (1 + w * qX ^ (step * (N - 1 - k)))) =
          ∏ j ∈ Finset.range N, (1 + w * qX ^ (step * j)) :=
        Finset.prod_range_reflect (fun j => 1 + w * qX ^ (step * j)) N
      rw [hfront, hrev]
    rw [hpart1, hpart2, mul_add, pow_add]
    ring
  rw [mul_assoc (z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2))),
    hLHS, finite_qbinomial_homog step (qX ^ (step * N)) z (2 * N)]
  rw [sum_range_two_mul_add_one N]
  conv_rhs =>
    rw [← mul_assoc, hfac, mul_add]
    arg 2
    rw [Finset.mul_sum]
  congr 1
  · have h2N : 2 * N - N = N := by omega
    rw [h2N, ← pow_mul, mul_add, pow_add]
    have : step * N * N = step * (N * N) := by ring
    rw [this]; ring
  · apply Finset.sum_congr rfl
    intro j hj
    have hmN : j + 1 ≤ N := Finset.mem_range.mp hj
    have hsym : qBinom step (2 * N) (N - (j + 1)) = qBinom step (2 * N) (N + (j + 1)) := by
      have h1 := qBinom_symm hstep (show N + (j + 1) ≤ 2 * N by omega)
      have h2 : 2 * N - (N + (j + 1)) = N - (j + 1) := by omega
      rwa [h2] at h1
    have hterm_add :
        qX ^ (step * ((N + (j + 1)) * (N + (j + 1) - 1) / 2)) * qBinom step (2 * N) (N + (j + 1)) *
          (qX ^ (step * N)) ^ (2 * N - (N + (j + 1))) * z ^ (N + (j + 1)) =
        z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2)) *
          (qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) * z ^ (j + 1)) := by
      have hsub : 2 * N - (N + (j + 1)) = N - (j + 1) := by omega
      rw [hsub, ← pow_mul, pow_add z N (j + 1)]
      have hexp := choose2_add hmN
      rw [Nat.add_sub_cancel] at hexp
      have heq : step * ((N + (j + 1)) * (N + (j + 1) - 1) / 2) + step * N * (N - (j + 1)) =
          step * (N * N + N * (N - 1) / 2) + step * ((j + 1) * j / 2) := by
        calc
          step * ((N + (j + 1)) * (N + (j + 1) - 1) / 2) + step * N * (N - (j + 1))
              = step * ((N + (j + 1)) * (N + (j + 1) - 1) / 2 + N * (N - (j + 1))) := by ring
          _ = step * (N * N + N * (N - 1) / 2 + (j + 1) * j / 2) := by rw [hexp]
          _ = step * (N * N + N * (N - 1) / 2) + step * ((j + 1) * j / 2) := by ring
      calc
        qX ^ (step * ((N + (j + 1)) * (N + (j + 1) - 1) / 2)) * qBinom step (2 * N) (N + (j + 1)) *
            qX ^ (step * N * (N - (j + 1))) * (z ^ N * z ^ (j + 1))
            = (qX ^ (step * ((N + (j + 1)) * (N + (j + 1) - 1) / 2)) *
                qX ^ (step * N * (N - (j + 1)))) *
              qBinom step (2 * N) (N + (j + 1)) * z ^ N * z ^ (j + 1) := by ring
        _ = qX ^ (step * (N * N + N * (N - 1) / 2) + step * ((j + 1) * j / 2)) *
              qBinom step (2 * N) (N + (j + 1)) * z ^ N * z ^ (j + 1) := by rw [← pow_add, heq]
        _ = z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2)) *
              (qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) * z ^ (j + 1)) := by
              rw [pow_add]; ring
    have hterm_sub :
        qX ^ (step * ((N - (j + 1)) * (N - (j + 1) - 1) / 2)) * qBinom step (2 * N) (N - (j + 1)) *
          (qX ^ (step * N)) ^ (2 * N - (N - (j + 1))) * z ^ (N - (j + 1)) =
        z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2)) *
          (qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) * w ^ (j + 1)) := by
      have hsub : 2 * N - (N - (j + 1)) = N + (j + 1) := by omega
      rw [hsub, hsym, ← pow_mul]
      have hexp := choose2_sub hmN
      rw [Nat.add_sub_cancel] at hexp
      have heq : step * ((N - (j + 1)) * (N - (j + 1) - 1) / 2) + step * N * (N + (j + 1)) =
          step * (N * N + N * (N - 1) / 2) + step * ((j + 1) * j / 2) + step * (j + 1) := by
        calc
          step * ((N - (j + 1)) * (N - (j + 1) - 1) / 2) + step * N * (N + (j + 1))
              = step * ((N - (j + 1)) * (N - (j + 1) - 1) / 2 + N * (N + (j + 1))) := by ring
          _ = step * (N * N + N * (N - 1) / 2 + (j + 1) * j / 2 + (j + 1)) := by rw [hexp]
          _ = step * (N * N + N * (N - 1) / 2) + step * ((j + 1) * j / 2) + step * (j + 1) := by ring
      have hzwm : qX ^ (step * (j + 1)) * z ^ (N - (j + 1)) = z ^ N * w ^ (j + 1) := by
        calc
          qX ^ (step * (j + 1)) * z ^ (N - (j + 1))
              = (qX ^ step) ^ (j + 1) * z ^ (N - (j + 1)) := by rw [← pow_mul]
          _ = (z * w) ^ (j + 1) * z ^ (N - (j + 1)) := by rw [hzw]
          _ = (z ^ (j + 1) * z ^ (N - (j + 1))) * w ^ (j + 1) := by rw [mul_pow]; ring
          _ = z ^ ((j + 1) + (N - (j + 1))) * w ^ (j + 1) := by rw [← pow_add]
          _ = z ^ N * w ^ (j + 1) := by rw [Nat.add_sub_of_le hmN]
      calc
        qX ^ (step * ((N - (j + 1)) * (N - (j + 1) - 1) / 2)) * qBinom step (2 * N) (N + (j + 1)) *
            qX ^ (step * N * (N + (j + 1))) * z ^ (N - (j + 1))
            = (qX ^ (step * ((N - (j + 1)) * (N - (j + 1) - 1) / 2)) *
                qX ^ (step * N * (N + (j + 1)))) *
              qBinom step (2 * N) (N + (j + 1)) * z ^ (N - (j + 1)) := by ring
        _ = qX ^ (step * (N * N + N * (N - 1) / 2) + step * ((j + 1) * j / 2) + step * (j + 1)) *
              qBinom step (2 * N) (N + (j + 1)) * z ^ (N - (j + 1)) := by rw [← pow_add, heq]
        _ = qX ^ (step * (N * N + N * (N - 1) / 2)) * qX ^ (step * ((j + 1) * j / 2)) *
              qBinom step (2 * N) (N + (j + 1)) * (qX ^ (step * (j + 1)) * z ^ (N - (j + 1))) := by
              rw [pow_add, pow_add]; ring
        _ = z ^ N * qX ^ (step * (N * N + N * (N - 1) / 2)) *
              (qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) * w ^ (j + 1)) := by
              rw [hzwm]; ring
    rw [hterm_add, hterm_sub]
    ring

/-- Infinite Jacobi triple product in `PowerSeries ℤ`:
for `c1 + c2 = step`, `1 ≤ c2`, `s^2 = 1`, `z = C s * X^c1`, `w = C s * X^c2`:
`(Q; Q)_∞ * ∏_{j ≥ 0} (1 + z * Q^j) * ∏_{j ≥ 0} (1 + w * Q^j) = 1 + ∑_{j ≥ 0} Q^((j+1)*j/2) * (z^(j+1) + w^(j+1))`.
Note `c1 = 0` is permitted (used for Gauss's triangular series `Ψ`)! -/
theorem jacobi_triple_product {step c1 c2 : ℕ} (hstep : 1 ≤ step) (hc2 : 1 ≤ c2) (hc : c1 + c2 = step)
    {s : ℤ} (hs : s * s = 1) :
    let z : PS := PowerSeries.C s * qX ^ c1
    let w : PS := PowerSeries.C s * qX ^ c2
    qPochInf (qX ^ step) step *
      ((1 + z) * infProd (fun j => 1 + z * qX ^ (step * (j + 1)))) *
      infProd (fun j => 1 + w * qX ^ (step * j)) =
      1 + infSum (fun j => qX ^ (step * ((j + 1) * j / 2)) * (z ^ (j + 1) + w ^ (j + 1))) := by
  intro z w
  have hQ0 : PowerSeries.coeff 0 (qX ^ step) = 0 := by
    simp [qX, PowerSeries.coeff_X_pow, show (0 : ℕ) ≠ step by omega]
  have hw0 : PowerSeries.coeff 0 w = 0 := by
    dsimp only [w]
    simp [qX, show (0 : ℕ) ≠ c2 by omega]
  have hps_z1 : ProdStable (fun j => 1 + z * qX ^ (step * (j + 1))) := by
    intro j
    have : 1 + z * qX ^ (step * (j + 1)) = 1 - (-z * qX ^ step) * qX ^ (step * j) := by
      have : step * (j + 1) = step + step * j := by ring
      rw [this, pow_add]; ring
    change EqMod j (1 + z * qX ^ (step * (j + 1))) 1
    rw [this]
    have ha0 : PowerSeries.coeff 0 (-z * qX ^ step) = 0 := by
      rw [PowerSeries.coeff_mul]; simp [hQ0]
    exact eqMod_mono (by nlinarith) (eqMod_one_sub_a_X_pow ha0 (step * j))
  have hps_w : ProdStable (fun j => 1 + w * qX ^ (step * j)) := by
    intro j
    have : 1 + w * qX ^ (step * j) = 1 - (-w) * qX ^ (step * j) := by ring
    change EqMod j (1 + w * qX ^ (step * j)) 1
    rw [this]
    have ha0 : PowerSeries.coeff 0 (-w) = 0 := by rw [map_neg, hw0, neg_zero]
    exact eqMod_mono (by nlinarith) (eqMod_one_sub_a_X_pow ha0 (step * j))
  -- Key lemma: `(Q; Q)_∞ * qBinom step (2*N) (N + m) ≡ 1 (mod X^(N - m + 1))`
  have hqbin_eqMod : ∀ N m, m ≤ N →
      EqMod (N - m) (qPochInf (qX ^ step) step * qBinom step (2 * N) (N + m)) 1 := by
    intro N m hm
    have hmul := qBinom_mul_qPoch step (2 * N) (N + m) (by omega)
    have h2N : 2 * N - (N + m) = N - m := by omega
    rw [h2N] at hmul
    -- Multiply by `qPochInf (Q^(N+m+1)) * qPochInf (Q^(N-m+1))`? Even simpler: cancel `qPoch (N+m) * qPoch (N-m)`!
    have hu : PowerSeries.coeff 0
        (qPoch (qX ^ step) step (N + m) * qPoch (qX ^ step) step (N - m)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_zero_qPoch _ _ _ hQ0, coeff_zero_qPoch _ _ _ hQ0, one_mul]
    apply eqMod_cancel_left hu
    have hL : qPoch (qX ^ step) step (N + m) * qPoch (qX ^ step) step (N - m) *
        (qPochInf (qX ^ step) step * qBinom step (2 * N) (N + m)) =
        qPochInf (qX ^ step) step * qPoch (qX ^ step) step (2 * N) := by
      calc
        qPoch (qX ^ step) step (N + m) * qPoch (qX ^ step) step (N - m) *
            (qPochInf (qX ^ step) step * qBinom step (2 * N) (N + m))
            = qPochInf (qX ^ step) step *
              (qBinom step (2 * N) (N + m) * qPoch (qX ^ step) step (N + m) *
                qPoch (qX ^ step) step (N - m)) := by ring
        _ = qPochInf (qX ^ step) step * qPoch (qX ^ step) step (2 * N) := by rw [hmul]
    rw [hL, mul_one]
    have h1 := infProd_eqMod_prod_range (prodStable_qPoch hQ0 hstep) (N := N - m) (M := N - m) le_rfl
    have h2 : EqMod (N - m) (qPoch (qX ^ step) step (2 * N)) (qPoch (qX ^ step) step (N - m)) :=
      prod_range_eqMod_of_ge (by omega) (fun j hj _ => eqMod_mono (by omega) (prodStable_qPoch hQ0 hstep j))
    have h3 : EqMod (N - m) (qPoch (qX ^ step) step (N + m)) (qPoch (qX ^ step) step (N - m)) :=
      prod_range_eqMod_of_ge (by omega) (fun j hj _ => eqMod_mono (by omega) (prodStable_qPoch hQ0 hstep j))
    exact eqMod_trans (eqMod_mul h1 h2) (eqMod_symm (eqMod_mul h3 (eqMod_refl _ _)))
  -- Prove the infinite identity modulo every degree `d` by taking `N = 2 * d + 2`!
  apply eq_of_eqMod
  intro d
  let N : ℕ := 2 * d + 2
  have hfin := finite_jacobi_triple hstep hc hs N
  have hP_z : (∏ j ∈ Finset.range N, (1 + z * qX ^ (step * j))) =
      (1 + z) * (∏ j ∈ Finset.range (N - 1), (1 + z * qX ^ (step * (j + 1)))) := by
    have hN1 : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN1, Finset.prod_range_succ']
    simp only [mul_zero, pow_zero, mul_one]
    rw [mul_comm]
  have hLHS_mod : EqMod d
      (qPochInf (qX ^ step) step *
        ((1 + z) * infProd (fun j => 1 + z * qX ^ (step * (j + 1)))) *
        infProd (fun j => 1 + w * qX ^ (step * j)))
      (qPochInf (qX ^ step) step *
        ((∏ j ∈ Finset.range N, (1 + z * qX ^ (step * j))) *
          (∏ j ∈ Finset.range N, (1 + w * qX ^ (step * j))))) := by
    rw [hP_z]
    have hz_mod := infProd_eqMod_prod_range hps_z1 (N := d) (M := N - 1) (by omega)
    have hw_mod := infProd_eqMod_prod_range hps_w (N := d) (M := N) (by omega)
    have h1 := eqMod_mul (eqMod_refl d (1 + z)) hz_mod
    have h2 := eqMod_mul (eqMod_refl d (qPochInf (qX ^ step) step)) (eqMod_mul h1 hw_mod)
    simpa only [mul_assoc] using h2
  have hRHS_mod : EqMod d
      (qPochInf (qX ^ step) step *
        (qBinom step (2 * N) N +
          ∑ j ∈ Finset.range N,
            qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) *
              (z ^ (j + 1) + w ^ (j + 1))))
      (1 + infSum (fun j => qX ^ (step * ((j + 1) * j / 2)) * (z ^ (j + 1) + w ^ (j + 1)))) := by
    rw [mul_add, Finset.mul_sum]
    have h0 := eqMod_mono (show d ≤ N - 0 by omega) (hqbin_eqMod N 0 (Nat.zero_le N))
    apply eqMod_add h0
    -- Split `range N` into `j ≤ d` (where `qPochInf * qBinom ≡ 1 mod d`) and `j > d` (where degree > d)!
    have hsum_stab : SumStable (fun j => qX ^ (step * ((j + 1) * j / 2)) * (z ^ (j + 1) + w ^ (j + 1))) := by
      intro j t htj
      -- Need `t < j → coeff t (X^(step * ((j+1)*j/2)) * (z^(j+1) + w^(j+1))) = 0`!
      -- Wait: if `j = 1`, `(1+1)*1/2 = 1`, `step * 1 ≥ 1 > t` when `t < 1` (`t = 0`)!
      -- In general `j ≤ (j + 1) * j / 2` for ALL `j ≥ 1` (since `j = 1 → 1`, `j ≥ 2 → (j+1)*j/2 ≥ j`)!
      have htri : j ≤ (j + 1) * j / 2 := by
        cases j with
        | zero => omega
        | succ k =>
          have : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
      exact coeff_X_pow_mul_zero _ (by nlinarith)
    have hinf := infSum_eqMod_sum_range hsum_stab (N := d) (M := N) (by omega)
    refine eqMod_trans ?_ (eqMod_symm hinf)
    apply eqMod_sum (Finset.range N)
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    by_cases hjd : j ≤ d
    · have hq := eqMod_mono (show d ≤ N - (j + 1) by omega) (hqbin_eqMod N (j + 1) (by omega))
      have hmul := eqMod_mul hq (eqMod_refl d (qX ^ (step * ((j + 1) * j / 2)) * (z ^ (j + 1) + w ^ (j + 1))))
      have hL1 : qPochInf (qX ^ step) step *
          (qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) * (z ^ (j + 1) + w ^ (j + 1))) =
          (qPochInf (qX ^ step) step * qBinom step (2 * N) (N + (j + 1))) *
          (qX ^ (step * ((j + 1) * j / 2)) * (z ^ (j + 1) + w ^ (j + 1))) := by ring
      rw [hL1]
      simpa only [one_mul] using hmul
    · intro t ht
      have htj : t < j := by omega
      have htri : j ≤ (j + 1) * j / 2 := by
        cases j with
        | zero => omega
        | succ k =>
          have : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
      have hdeg : t < step * ((j + 1) * j / 2) := by nlinarith
      have hL1 : qPochInf (qX ^ step) step *
          (qX ^ (step * ((j + 1) * j / 2)) * qBinom step (2 * N) (N + (j + 1)) * (z ^ (j + 1) + w ^ (j + 1))) =
          qX ^ (step * ((j + 1) * j / 2)) *
          (qPochInf (qX ^ step) step * qBinom step (2 * N) (N + (j + 1)) * (z ^ (j + 1) + w ^ (j + 1))) := by ring
      rw [hL1, coeff_X_pow_mul_zero _ hdeg, coeff_X_pow_mul_zero _ hdeg]
  rw [hfin] at hLHS_mod
  exact eqMod_trans hLHS_mod hRHS_mod

/-! Named canonical series and four Jacobi specializations -/

noncomputable def P_inf : PS := qPochInf (qX ^ 2) 2
noncomputable def D_inf : PS := qPochInf (-(qX ^ 2)) 2
noncomputable def P4_inf : PS := qPochInf (qX ^ 4) 4
noncomputable def O_inf : PS := qPochInf qX 2
noncomputable def invD_inf : PS := invQPochInfMon (-1) 2 2
noncomputable def invO_inf : PS := invQPochInfMon 1 1 2
noncomputable def Psi : PS := infSum (fun k => qX ^ (k * (k + 1) / 2))
noncomputable def G_ser : PS := D_inf * Psi

lemma P_inf_mul_D_inf : P_inf * D_inf = P4_inf := by
  have h1 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have h2 : PowerSeries.coeff 0 (-(qX ^ 2)) = 0 := by rw [map_neg, h1, neg_zero]
  unfold P_inf D_inf P4_inf qPochInf
  rw [infProd_mul (prodStable_qPoch h1 (by omega)) (prodStable_qPoch h2 (by omega))]
  apply PowerSeries.ext
  intro d
  simp only [infProd, PowerSeries.coeff_mk]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have h4 : (qX ^ 2 * qX ^ (2 * j)) * (qX ^ 2 * qX ^ (2 * j)) = qX ^ 4 * qX ^ (4 * j) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  calc
    (1 - qX ^ 2 * qX ^ (2 * j)) * (1 - -(qX ^ 2) * qX ^ (2 * j))
        = 1 - (qX ^ 2 * qX ^ (2 * j)) * (qX ^ 2 * qX ^ (2 * j)) := by ring
    _ = 1 - qX ^ 4 * qX ^ (4 * j) := by rw [h4]

lemma D_inf_mul_invD_inf : D_inf * invD_inf = 1 := by
  have h := qPochInf_mul_invQPochInfMon (-1) (c := 2) (step := 2) (by omega) (by omega)
  simpa [D_inf, invD_inf] using h

lemma O_inf_mul_invO_inf : O_inf * invO_inf = 1 := by
  have h := qPochInf_mul_invQPochInfMon 1 (c := 1) (step := 2) (by omega) (by omega)
  simpa [O_inf, invO_inf] using h

/-- Euler's pentagonal number theorem for `P_inf = (q^2; q^2)_∞`:
`P_inf = 1 + ∑_{j ≥ 0} (-1)^(j+1) * (q^((j+1)*(3*(j+1)-1)) + q^((j+1)*(3*(j+1)+1)))`. -/
theorem euler_pentagonal_P :
    P_inf = 1 + infSum (fun j =>
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
        (qX ^ ((j + 1) * (3 * (j + 1) - 1)) + qX ^ ((j + 1) * (3 * (j + 1) + 1)))) := by
  have hJ := jacobi_triple_product (step := 6) (c1 := 2) (c2 := 4) (by omega) (by omega) rfl
    (s := -1) (by decide)
  dsimp only at hJ
  have hLHS : qPochInf (qX ^ 6) 6 *
      ((1 + PowerSeries.C (-1) * qX ^ 2) *
        infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 2 * qX ^ (6 * (j + 1)))) *
      infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 4 * qX ^ (6 * j)) = P_inf := by
    have h6 : PowerSeries.coeff 0 (qX ^ 6) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have h4 : PowerSeries.coeff 0 (qX ^ 4) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have hz_rew : (1 + PowerSeries.C (-1) * qX ^ 2) *
        infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 2 * qX ^ (6 * (j + 1))) =
        qPochInf (qX ^ 2) 6 := by
      rw [qPochInf_cons h2 (by omega)]
      congr 1
      · simp [sub_eq_add_neg]
      · unfold qPochInf
        apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        have : 6 * (j + 1) = 6 + 6 * j := by ring
        rw [this, pow_add]; simp [sub_eq_add_neg]; ring
    have hw_rew : infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 4 * qX ^ (6 * j)) =
        qPochInf (qX ^ 4) 6 := by
      unfold qPochInf
      apply PowerSeries.ext; intro d
      simp only [infProd, PowerSeries.coeff_mk]
      congr 1; apply Finset.prod_congr rfl; intro j _
      simp [sub_eq_add_neg]
    rw [hz_rew, hw_rew]
    -- Combine residues 0, 2, 4 mod 6 into `P_inf = (q^2; q^2)_∞`
    apply eq_of_eqMod
    intro N
    have hP6 := infProd_eqMod_prod_range (prodStable_qPoch (step := 6) h6 (by omega)) (N := N) (M := N) le_rfl
    have hP2 := infProd_eqMod_prod_range (prodStable_qPoch (step := 6) h2 (by omega)) (N := N) (M := N) le_rfl
    have hP4 := infProd_eqMod_prod_range (prodStable_qPoch (step := 6) h4 (by omega)) (N := N) (M := N) le_rfl
    have hPall := infProd_eqMod_prod_range (prodStable_qPoch h2 (by omega : 1 ≤ 2)) (N := N) (M := 3 * N) (by omega)
    have hcomb : ∀ M,
        (∏ j ∈ Finset.range M, (1 - qX ^ 6 * qX ^ (6 * j))) *
        (∏ j ∈ Finset.range M, (1 - qX ^ 2 * qX ^ (6 * j))) *
        (∏ j ∈ Finset.range M, (1 - qX ^ 4 * qX ^ (6 * j))) =
        ∏ j ∈ Finset.range (3 * M), (1 - qX ^ 2 * qX ^ (2 * j)) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
        conv_rhs => rw [h3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        have e1 : qX ^ 2 * qX ^ (2 * (3 * k)) = qX ^ 2 * qX ^ (6 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have e2 : qX ^ 2 * qX ^ (2 * (3 * k + 1)) = qX ^ 4 * qX ^ (6 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have e3 : qX ^ 2 * qX ^ (2 * (3 * k + 1 + 1)) = qX ^ 6 * qX ^ (6 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [e1, e2, e3]; ring
    have hm := eqMod_mul (eqMod_mul hP6 hP2) hP4
    rw [hcomb N] at hm
    exact eqMod_trans hm (eqMod_symm hPall)
  rw [hLHS] at hJ
  rw [hJ]
  congr 1
  apply infSum_congr
  intro j
  have h1 : (PowerSeries.C (-1 : ℤ) * qX ^ 2) ^ (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (2 * (j + 1)) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  have h2 : (PowerSeries.C (-1 : ℤ) * qX ^ 4) ^ (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (4 * (j + 1)) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [h1, h2]
  have htri : 6 * ((j + 1) * j / 2) = 3 * (j + 1) * j := by
    rcases two_dvd_mul_pred (j + 1) with ⟨a, ha⟩
    rw [Nat.add_sub_cancel] at ha
    have hdiv : (j + 1) * j / 2 = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; linarith
  have he1 : 6 * ((j + 1) * j / 2) + 2 * (j + 1) = (j + 1) * (3 * (j + 1) - 1) := by
    rw [htri]
    have hsub : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    rw [hsub]; ring
  have he2 : 6 * ((j + 1) * j / 2) + 4 * (j + 1) = (j + 1) * (3 * (j + 1) + 1) := by
    rw [htri]; ring
  calc
    qX ^ (6 * ((j + 1) * j / 2)) *
        (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (2 * (j + 1)) +
         PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (4 * (j + 1)))
        = PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
          (qX ^ (6 * ((j + 1) * j / 2)) * qX ^ (2 * (j + 1)) +
           qX ^ (6 * ((j + 1) * j / 2)) * qX ^ (4 * (j + 1))) := by ring
    _ = PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
          (qX ^ ((j + 1) * (3 * (j + 1) - 1)) + qX ^ ((j + 1) * (3 * (j + 1) + 1))) := by
          rw [← pow_add, ← pow_add, he1, he2]

/-- Euler's pentagonal number theorem for `P4_inf = (q^4; q^4)_∞`. -/
theorem euler_pentagonal_P4 :
    P4_inf = 1 + infSum (fun j =>
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
        (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1)) + qX ^ (2 * (j + 1) * (3 * (j + 1) + 1)))) := by
  have hJ := jacobi_triple_product (step := 12) (c1 := 4) (c2 := 8) (by omega) (by omega) rfl
    (s := -1) (by decide)
  dsimp only at hJ
  have hLHS : qPochInf (qX ^ 12) 12 *
      ((1 + PowerSeries.C (-1) * qX ^ 4) *
        infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 4 * qX ^ (12 * (j + 1)))) *
      infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 8 * qX ^ (12 * j)) = P4_inf := by
    have h12 : PowerSeries.coeff 0 (qX ^ 12) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have h4 : PowerSeries.coeff 0 (qX ^ 4) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have h8 : PowerSeries.coeff 0 (qX ^ 8) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have hz_rew : (1 + PowerSeries.C (-1) * qX ^ 4) *
        infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 4 * qX ^ (12 * (j + 1))) =
        qPochInf (qX ^ 4) 12 := by
      rw [qPochInf_cons h4 (by omega)]
      congr 1
      · simp [sub_eq_add_neg]
      · unfold qPochInf
        apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        have : 12 * (j + 1) = 12 + 12 * j := by ring
        rw [this, pow_add]; simp [sub_eq_add_neg]; ring
    have hw_rew : infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 8 * qX ^ (12 * j)) =
        qPochInf (qX ^ 8) 12 := by
      unfold qPochInf
      apply PowerSeries.ext; intro d
      simp only [infProd, PowerSeries.coeff_mk]
      congr 1; apply Finset.prod_congr rfl; intro j _
      simp [sub_eq_add_neg]
    rw [hz_rew, hw_rew]
    apply eq_of_eqMod
    intro N
    have hP12 := infProd_eqMod_prod_range (prodStable_qPoch (step := 12) h12 (by omega)) (N := N) (M := N) le_rfl
    have hP4 := infProd_eqMod_prod_range (prodStable_qPoch (step := 12) h4 (by omega)) (N := N) (M := N) le_rfl
    have hP8 := infProd_eqMod_prod_range (prodStable_qPoch (step := 12) h8 (by omega)) (N := N) (M := N) le_rfl
    have hPall := infProd_eqMod_prod_range (prodStable_qPoch h4 (by omega : 1 ≤ 4)) (N := N) (M := 3 * N) (by omega)
    have hcomb : ∀ M,
        (∏ j ∈ Finset.range M, (1 - qX ^ 12 * qX ^ (12 * j))) *
        (∏ j ∈ Finset.range M, (1 - qX ^ 4 * qX ^ (12 * j))) *
        (∏ j ∈ Finset.range M, (1 - qX ^ 8 * qX ^ (12 * j))) =
        ∏ j ∈ Finset.range (3 * M), (1 - qX ^ 4 * qX ^ (4 * j)) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
        conv_rhs => rw [h3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
        have e1 : qX ^ 4 * qX ^ (4 * (3 * k)) = qX ^ 4 * qX ^ (12 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have e2 : qX ^ 4 * qX ^ (4 * (3 * k + 1)) = qX ^ 8 * qX ^ (12 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have e3 : qX ^ 4 * qX ^ (4 * (3 * k + 1 + 1)) = qX ^ 12 * qX ^ (12 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [e1, e2, e3]; ring
    have hm := eqMod_mul (eqMod_mul hP12 hP4) hP8
    rw [hcomb N] at hm
    exact eqMod_trans hm (eqMod_symm hPall)
  rw [hLHS] at hJ
  rw [hJ]
  congr 1
  apply infSum_congr
  intro j
  have h1 : (PowerSeries.C (-1 : ℤ) * qX ^ 4) ^ (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (4 * (j + 1)) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  have h2 : (PowerSeries.C (-1 : ℤ) * qX ^ 8) ^ (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (8 * (j + 1)) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [h1, h2]
  have htri : 12 * ((j + 1) * j / 2) = 6 * (j + 1) * j := by
    rcases two_dvd_mul_pred (j + 1) with ⟨a, ha⟩
    rw [Nat.add_sub_cancel] at ha
    have hdiv : (j + 1) * j / 2 = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; linarith
  have he1 : 12 * ((j + 1) * j / 2) + 4 * (j + 1) = 2 * (j + 1) * (3 * (j + 1) - 1) := by
    rw [htri]
    have hsub : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    rw [hsub]; ring
  have he2 : 12 * ((j + 1) * j / 2) + 8 * (j + 1) = 2 * (j + 1) * (3 * (j + 1) + 1) := by
    rw [htri]; ring
  calc
    qX ^ (12 * ((j + 1) * j / 2)) *
        (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (4 * (j + 1)) +
         PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (8 * (j + 1)))
        = PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
          (qX ^ (12 * ((j + 1) * j / 2)) * qX ^ (4 * (j + 1)) +
           qX ^ (12 * ((j + 1) * j / 2)) * qX ^ (8 * (j + 1))) := by ring
    _ = PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
          (qX ^ (2 * (j + 1) * (3 * (j + 1) - 1)) + qX ^ (2 * (j + 1) * (3 * (j + 1) + 1))) := by
          rw [← pow_add, ← pow_add, he1, he2]

/-- Gauss's triangular-number identity: `O_inf * Psi = P_inf`, hence `O_inf * G_ser = P4_inf`. -/
theorem gauss_psi_identity : O_inf * Psi = P_inf := by
  have hJ := jacobi_triple_product (step := 1) (c1 := 0) (c2 := 1) le_rfl le_rfl rfl
    (s := 1) (by decide)
  dsimp only at hJ
  simp only [map_one, pow_zero, pow_one, one_mul, mul_one, one_pow] at hJ
  -- `hJ : qPochInf qX 1 * (2 * infProd (1 + X^(j+1))) * infProd (1 + X^(j+1)) = 1 + infSum (X^(T_j) * (1 + X^(j+1)))`
  -- Wait: `qPochInf qX 1 = (q; q)_∞`, `infProd (1 + X^(j+1)) = (-q; q)_∞`.
  -- So LHS = `2 * (q; q)_∞ * (-q; q)_∞ * (-q; q)_∞ = 2 * (q^2; q^2)_∞ * (-q; q)_∞`
  -- Multiplying by `O_inf = (q; q^2)_∞` turns `(-q; q)_∞ * (q; q^2)_∞ = (-q; q)_∞ * (q; q)_∞ / (q^2; q^2)_∞ = (q^2; q^2)_∞ / (q^2; q^2)_∞ = 1`!
  -- Actually simpler: `O_inf * (qPochInf qX 1 * (-q; q)_∞^2) = P_inf`? Let's check!
  -- `(q; q^2)_∞ * (q; q)_∞ * (-q; q)_∞^2 = (q; q^2)_∞ * (q^2; q^2)_∞ * (-q; q)_∞`
  -- And `(q; q)_∞ = (q; q^2)_∞ * (q^2; q^2)_∞` -> NO, `O_inf * (-q; q)_∞ = (q; q^2)_∞ * (-q; q^2)_∞ * (-q^2; q^2)_∞ = (q^2; q^4)_∞ * (-q^2; q^2)_∞`
  --Wait: Euler's identity is `(q; q^2)_∞ * (-q; q)_∞ = 1`! Let's prove `O_inf * (-q; q)_∞ = 1` in 6 lines!
  have h1 : PowerSeries.coeff 0 qX = 0 := by simp [qX, PowerSeries.coeff_X]
  have h2 : PowerSeries.coeff 0 (qX ^ 2) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
  have hneg1 : PowerSeries.coeff 0 (-qX) = 0 := by rw [map_neg, h1, neg_zero]
  have hneg2 : PowerSeries.coeff 0 (-(qX ^ 2)) = 0 := by rw [map_neg, h2, neg_zero]
  -- Euler's distinct=odd identity: `O_inf * qPochInf (-qX) 1 = 1`
  have heuler : O_inf * qPochInf (-qX) 1 = 1 := by
    have hsplit : qPochInf qX 1 = O_inf * P_inf := by
      unfold O_inf P_inf
      unfold qPochInf
      rw [infProd_even_odd (prodStable_qPoch h1 le_rfl)]
      congr 1
      · apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        simp
      · apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        have : qX * qX ^ (1 * (2 * j + 1)) = qX ^ 2 * qX ^ (2 * j) := by
          rw [one_mul, ← pow_succ', ← pow_add]; congr 1; ring
        rw [this]
    have hprod_neg : qPochInf qX 1 * qPochInf (-qX) 1 = P_inf := by
      unfold P_inf
      unfold qPochInf
      rw [infProd_mul (prodStable_qPoch h1 le_rfl) (prodStable_qPoch hneg1 le_rfl)]
      apply PowerSeries.ext; intro d
      simp only [infProd, PowerSeries.coeff_mk]
      congr 1; apply Finset.prod_congr rfl; intro j _
      have hexp : (qX * qX ^ (1 * j)) * (qX * qX ^ (1 * j)) = qX ^ 2 * qX ^ (2 * j) := by
        rw [one_mul, ← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
      calc
        (1 - qX * qX ^ (1 * j)) * (1 - -qX * qX ^ (1 * j))
            = 1 - (qX * qX ^ (1 * j)) * (qX * qX ^ (1 * j)) := by ring
        _ = 1 - qX ^ 2 * qX ^ (2 * j) := by rw [hexp]
    apply mul_left_cancel_unit (coeff_zero_qPochInf h2 (by omega : 1 ≤ 2))
    calc
      P_inf * (O_inf * qPochInf (-qX) 1)
          = (O_inf * P_inf) * qPochInf (-qX) 1 := by ring
      _ = qPochInf qX 1 * qPochInf (-qX) 1 := by rw [← hsplit]
      _ = P_inf := hprod_neg
      _ = P_inf * 1 := (mul_one _).symm
  -- Rewrite LHS of `hJ` as `2 * P_inf * qPochInf (-qX) 1`!
  have hInf_eq : infProd (fun j => 1 + qX ^ (j + 1)) = qPochInf (-qX) 1 := by
    unfold qPochInf
    apply PowerSeries.ext; intro d
    simp only [infProd, PowerSeries.coeff_mk]
    congr 1; apply Finset.prod_congr rfl; intro j _
    rw [one_mul, neg_mul, sub_neg_eq_add, pow_succ']
  have hInf_eq' : infProd (fun j => 1 + qX * qX ^ j) = qPochInf (-qX) 1 := by
    unfold qPochInf
    apply PowerSeries.ext; intro d
    simp only [infProd, PowerSeries.coeff_mk]
    congr 1; apply Finset.prod_congr rfl; intro j _
    rw [one_mul, neg_mul, sub_neg_eq_add]
  have hLHS_J : qPochInf qX 1 * ((1 + 1) * infProd (fun j => 1 + qX ^ (j + 1))) *
      infProd (fun j => 1 + qX * qX ^ j) = 2 * P_inf * qPochInf (-qX) 1 := by
    rw [hInf_eq, hInf_eq']
    have hprod_neg : qPochInf qX 1 * qPochInf (-qX) 1 = P_inf := by
      unfold P_inf
      unfold qPochInf
      rw [infProd_mul (prodStable_qPoch h1 le_rfl) (prodStable_qPoch hneg1 le_rfl)]
      apply PowerSeries.ext; intro d
      simp only [infProd, PowerSeries.coeff_mk]
      congr 1; apply Finset.prod_congr rfl; intro j _
      have hexp : (qX * qX ^ (1 * j)) * (qX * qX ^ (1 * j)) = qX ^ 2 * qX ^ (2 * j) := by
        rw [one_mul, ← pow_succ', ← pow_add, ← pow_add]; congr 1; ring
      calc
        (1 - qX * qX ^ (1 * j)) * (1 - -qX * qX ^ (1 * j))
            = 1 - (qX * qX ^ (1 * j)) * (qX * qX ^ (1 * j)) := by ring
        _ = 1 - qX ^ 2 * qX ^ (2 * j) := by rw [hexp]
    calc
      qPochInf qX 1 * ((1 + 1) * qPochInf (-qX) 1) * qPochInf (-qX) 1
          = 2 * (qPochInf qX 1 * qPochInf (-qX) 1) * qPochInf (-qX) 1 := by ring
      _ = 2 * P_inf * qPochInf (-qX) 1 := by rw [hprod_neg]
  -- Rewrite RHS of `hJ` as `2 * Psi`!
  have hPsi_stable : SumStable (fun k => qX ^ (k * (k + 1) / 2)) := by
    intro k d hdk
    have hle : k ≤ k * (k + 1) / 2 := by
      cases k with
      | zero => omega
      | succ m =>
        have : 2 * (m + 1) ≤ (m + 1) * (m + 2) := by
          rw [mul_comm 2 (m + 1)]
          exact Nat.mul_le_mul_left (m + 1) (by omega)
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by linarith)
    have hne : d ≠ k * (k + 1) / 2 := by omega
    simp [qX, PowerSeries.coeff_X_pow, hne]
  have hRHS_J : 1 + infSum (fun j => qX ^ ((j + 1) * j / 2) * (1 + qX ^ (j + 1))) = 2 * Psi := by
    have hsum_add : infSum (fun j => qX ^ ((j + 1) * j / 2) * (1 + qX ^ (j + 1))) =
        infSum (fun j => qX ^ (j * (j + 1) / 2)) +
        infSum (fun j => qX ^ ((j + 1) * (j + 2) / 2)) := by
      rw [← infSum_add]
      apply infSum_congr
      intro j
      rw [mul_add, mul_one, ← pow_add, mul_comm (j + 1) j]
      congr 2
      have htri : (j + 1) * (j + 2) / 2 = j * (j + 1) / 2 + (j + 1) := by
        have := choose2_succ (j + 1)
        rw [Nat.add_sub_cancel] at this
        simpa [mul_comm] using this
      exact htri.symm
    have hcons : Psi = 1 + infSum (fun j => qX ^ ((j + 1) * (j + 2) / 2)) := by
      unfold Psi
      rw [infSum_cons hPsi_stable]
      simp
    rw [hsum_add]
    change 1 + (Psi + infSum (fun j => qX ^ ((j + 1) * (j + 2) / 2))) = 2 * Psi
    calc
      1 + (Psi + infSum (fun j => qX ^ ((j + 1) * (j + 2) / 2)))
          = Psi + (1 + infSum (fun j => qX ^ ((j + 1) * (j + 2) / 2))) := by ring
      _ = Psi + Psi := by rw [← hcons]
      _ = 2 * Psi := by ring
  rw [hLHS_J, hRHS_J] at hJ
  -- Multiply both sides of `hJ` by `O_inf` and cancel `2`!
  have h2eq : 2 * (O_inf * Psi) = 2 * P_inf := by
    calc
      2 * (O_inf * Psi) = O_inf * (2 * Psi) := by ring
      _ = O_inf * (2 * P_inf * qPochInf (-qX) 1) := by rw [← hJ]
      _ = 2 * P_inf * (O_inf * qPochInf (-qX) 1) := by ring
      _ = 2 * P_inf := by rw [heuler, mul_one]
  apply PowerSeries.ext
  intro d
  have hd := congrArg (PowerSeries.coeff d) h2eq
  have h2L : PowerSeries.coeff d (2 * (O_inf * Psi)) = 2 * PowerSeries.coeff d (O_inf * Psi) := by
    change PowerSeries.coeff d (PowerSeries.C 2 * (O_inf * Psi)) = _
    rw [PowerSeries.coeff_C_mul]
  have h2R : PowerSeries.coeff d (2 * P_inf) = 2 * PowerSeries.coeff d P_inf := by
    change PowerSeries.coeff d (PowerSeries.C 2 * P_inf) = _
    rw [PowerSeries.coeff_C_mul]
  rw [h2L, h2R] at hd
  linarith

lemma O_inf_mul_G_ser : O_inf * G_ser = P4_inf := by
  unfold G_ser
  calc
    O_inf * (D_inf * Psi) = D_inf * (O_inf * Psi) := by ring
    _ = D_inf * P_inf := by rw [gauss_psi_identity]
    _ = P_inf * D_inf := mul_comm _ _
    _ = P4_inf := P_inf_mul_D_inf

/-- Jacobi identity for `K = ∑_{k ∈ ℤ} (-1)^k q^(2k^2+k) = O_inf * P4_inf`. -/
noncomputable def K_ser : PS :=
  1 + infSum (fun j =>
    PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
      (qX ^ (2 * (j + 1) ^ 2 - (j + 1)) + qX ^ (2 * (j + 1) ^ 2 + (j + 1))))

theorem jacobi_K_identity : O_inf * P4_inf = K_ser := by
  have hJ := jacobi_triple_product (step := 4) (c1 := 1) (c2 := 3) (by omega) (by omega) rfl
    (s := -1) (by decide)
  dsimp only at hJ
  have hLHS : qPochInf (qX ^ 4) 4 *
      ((1 + PowerSeries.C (-1) * qX ^ 1) *
        infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 1 * qX ^ (4 * (j + 1)))) *
      infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 3 * qX ^ (4 * j)) = O_inf * P4_inf := by
    have h1 : PowerSeries.coeff 0 qX = 0 := by simp [qX, PowerSeries.coeff_X]
    have h3 : PowerSeries.coeff 0 (qX ^ 3) = 0 := by simp [qX, PowerSeries.coeff_X_pow]
    have hz_rew : (1 + PowerSeries.C (-1) * qX ^ 1) *
        infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 1 * qX ^ (4 * (j + 1))) =
        qPochInf qX 4 := by
      rw [qPochInf_cons h1 (by omega)]
      congr 1
      · simp [sub_eq_add_neg]
      · unfold qPochInf
        apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        have : 4 * (j + 1) = 4 + 4 * j := by ring
        rw [this, pow_add]; simp [sub_eq_add_neg]; ring
    have hw_rew : infProd (fun j => 1 + PowerSeries.C (-1) * qX ^ 3 * qX ^ (4 * j)) =
        qPochInf (qX ^ 3) 4 := by
      unfold qPochInf
      apply PowerSeries.ext; intro d
      simp only [infProd, PowerSeries.coeff_mk]
      congr 1; apply Finset.prod_congr rfl; intro j _
      simp [sub_eq_add_neg]
    have hO_split : O_inf = qPochInf qX 4 * qPochInf (qX ^ 3) 4 := by
      unfold O_inf qPochInf
      rw [infProd_even_odd (prodStable_qPoch h1 (by omega : 1 ≤ 2))]
      congr 1
      · apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        have : 2 * (2 * j) = 4 * j := by ring
        rw [this]
      · apply PowerSeries.ext; intro d
        simp only [infProd, PowerSeries.coeff_mk]
        congr 1; apply Finset.prod_congr rfl; intro j _
        have : qX * qX ^ (2 * (2 * j + 1)) = qX ^ 3 * qX ^ (4 * j) := by
          rw [← pow_succ', ← pow_add]; congr 1; ring
        rw [this]
    rw [hz_rew, hw_rew, hO_split]
    unfold P4_inf; ring
  rw [hLHS] at hJ
  rw [hJ]
  unfold K_ser
  congr 1
  apply infSum_congr
  intro j
  have h1 : (PowerSeries.C (-1 : ℤ) * qX ^ 1) ^ (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (j + 1) := by
    rw [pow_one, mul_pow, ← map_pow]
  have h2 : (PowerSeries.C (-1 : ℤ) * qX ^ 3) ^ (j + 1) =
      PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (3 * (j + 1)) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [h1, h2]
  have htri : 4 * ((j + 1) * j / 2) = 2 * (j + 1) * j := by
    rcases two_dvd_mul_pred (j + 1) with ⟨a, ha⟩
    rw [Nat.add_sub_cancel] at ha
    have hdiv : (j + 1) * j / 2 = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; linarith
  have he1 : 4 * ((j + 1) * j / 2) + (j + 1) = 2 * (j + 1) ^ 2 - (j + 1) := by
    rw [htri]
    have : 2 * (j + 1) ^ 2 = 2 * (j + 1) * j + (j + 1) + (j + 1) := by ring
    omega
  have he2 : 4 * ((j + 1) * j / 2) + 3 * (j + 1) = 2 * (j + 1) ^ 2 + (j + 1) := by
    rw [htri]; ring
  calc
    qX ^ (4 * ((j + 1) * j / 2)) *
        (PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (j + 1) +
         PowerSeries.C ((-1 : ℤ) ^ (j + 1)) * qX ^ (3 * (j + 1)))
        = PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
          (qX ^ (4 * ((j + 1) * j / 2)) * qX ^ (j + 1) +
           qX ^ (4 * ((j + 1) * j / 2)) * qX ^ (3 * (j + 1))) := by ring
    _ = PowerSeries.C ((-1 : ℤ) ^ (j + 1)) *
          (qX ^ (2 * (j + 1) ^ 2 - (j + 1)) + qX ^ (2 * (j + 1) ^ 2 + (j + 1))) := by
          rw [← pow_add, ← pow_add, he1, he2]

end Tripod
