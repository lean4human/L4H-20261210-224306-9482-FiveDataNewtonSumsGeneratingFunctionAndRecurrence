import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

open scoped BigOperators
open Finset PowerSeries

/-- Five multiplicities, corresponding to weights one through five. -/
abbrev A301420Multiplicity := Fin 5 → ℕ

/-- The number of factors in a monomial. -/
noncomputable def a301420Count (m : A301420Multiplicity) : ℕ := ∑ i, m i

/-- The weighted degree of a monomial. -/
noncomputable def a301420Degree (m : A301420Multiplicity) : ℕ := ∑ i, (i.val + 1) * m i

/-- All multiplicity vectors of the given weighted degree, each occurring once. -/
noncomputable def a301420Multiplicities (k : ℕ) : Finset A301420Multiplicity :=
  (range (k + 1)).biUnion fun r => (piAntidiag univ r).filter fun m => a301420Degree m = k

/-- The coefficient of a single monomial before any data valuation. -/
noncomputable def a301420LiteralCoefficient (k : ℕ+) (m : A301420Multiplicity) : ℚ :=
  ((k : ℕ) : ℚ) / (5 * (a301420Count m : ℚ)) * (-1) ^ ((k : ℕ) + a301420Count m) *
    (((a301420Count m).factorial : ℚ) / (∏ i, ((m i).factorial : ℚ))) *
      ∏ i, ((5 : ℕ).choose (i.val + 1) : ℚ) ^ m i

/-- A301420, defined only at positive indices by strict positivity of each monomial. -/
noncomputable def a301420PositiveCoefficient (k : ℕ+) : ℚ :=
  ∑ m ∈ a301420Multiplicities k, if 0 < a301420LiteralCoefficient k m then a301420LiteralCoefficient k m else 0

/-- The shifted series has coefficient a(n+1) at degree n. -/
noncomputable def a301420PositiveSeries : ℚ⟦X⟧ := mk fun n => a301420PositiveCoefficient ⟨n + 1, by omega⟩

/-- The exact order-fourteen relation on the positive-index domain. -/
def a301420Recurrence (a : ℕ+ → ℚ) : Prop :=
  ∀ n : ℕ+, a (n + 14) = 7 * a (n + 13) - a (n + 12) - 6 * a (n + 11) +
    2 * a (n + 10) - a (n + 9) + 4 * a (n + 8) + a (n + 7) +
    4 * a (n + 5) + 2 * a (n + 4) - a (n + 3) - 5 * a (n + 2) -
    4 * a (n + 1) - a n

/-- The two formulas for the five-data sequence. -/
def wishpool_target_prop : Prop :=
    a301420PositiveSeries = (1 - X * (1 + X) ^ 4) *
      (((1 - X) * (2 - (1 + X) ^ 5)) : ℚ⟦X⟧)⁻¹ ∧
      a301420Recurrence a301420PositiveCoefficient
