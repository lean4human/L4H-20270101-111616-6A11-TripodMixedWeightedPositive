import Mathlib.RingTheory.PowerSeries.Basic

open scoped BigOperators

/-- In degree t the inverse of 1 - sign * X^step contributes sign^(t/step)
exactly when step divides t. All steps used below are positive. -/
noncomputable def tripodGeometric (sign : ℤ) (step : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if step ∣ t then sign ^ (t / step) else 0

/-- Truncate the formal series past the requested degree. base is the
side-factor spacing; leftWeight and rightWeight govern the leading monomial. -/
noncomputable def tripodTrunc (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (degree : ℕ) : PowerSeries ℤ :=
  ∑ m ∈ Finset.range (degree + 1), ∑ n ∈ Finset.range (degree + 1),
    (PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * n) *
    (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
    (∏ j ∈ Finset.range n, tripodGeometric b (base * (j + 1))) *
    (∏ j ∈ Finset.range (degree + 1), tripodGeometric c (base * (m + n + j) + 1))

noncomputable def tripodCoeff (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (degree : ℕ) : ℤ :=
  PowerSeries.coeff degree (tripodTrunc base leftWeight rightWeight a b c degree)

noncomputable def tripodWeightedCoeff (base leftWeight rightWeight productStep : ℕ)
    (a b c : ℤ) (degree : ℕ) : ℤ :=
  PowerSeries.coeff degree
    ((∏ j ∈ Finset.range (degree + 1),
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (productStep * (j + 1)))) *
      tripodTrunc base leftWeight rightWeight a b c degree)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 ≤ tripodWeightedCoeff 2 1 2 4 (-1) (-1) 1 n
