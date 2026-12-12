-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums

open D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums
  (count degree multiplicities literalCoefficient positiveCoefficient positiveSeries recurrence result)

private theorem a301420Multiplicities_eq (k : ℕ) :
    a301420Multiplicities k = multiplicities k := by
  apply Finset.ext
  intro m
  simp only [a301420Multiplicities, multiplicities, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_piAntidiag, a301420Degree, degree]

private theorem a301420LiteralCoefficient_eq (k : ℕ+) (m : A301420Multiplicity) :
    a301420LiteralCoefficient k m = literalCoefficient k m := by
  simp only [a301420LiteralCoefficient, literalCoefficient, a301420Count, count]

private theorem a301420PositiveCoefficient_eq (k : ℕ+) :
    a301420PositiveCoefficient k = positiveCoefficient k := by
  unfold a301420PositiveCoefficient positiveCoefficient
  rw [a301420Multiplicities_eq]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : 0 < literalCoefficient k m
  · have h' : 0 < a301420LiteralCoefficient k m := by
      simpa only [a301420LiteralCoefficient_eq] using h
    simpa only [if_pos h', if_pos h] using (a301420LiteralCoefficient_eq k m)
  · have h' : ¬ 0 < a301420LiteralCoefficient k m := by
      simpa only [a301420LiteralCoefficient_eq] using h
    simp only [if_neg h', if_neg h]

private theorem a301420PositiveSeries_eq : a301420PositiveSeries = positiveSeries := by
  ext n
  simp only [a301420PositiveSeries, positiveSeries, PowerSeries.coeff_mk,
    a301420PositiveCoefficient_eq]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨a301420PositiveSeries_eq.trans result.1, ?_⟩
  have upstreamRecurrence := result.2
  unfold recurrence at upstreamRecurrence
  unfold a301420Recurrence
  intro n
  simp only [a301420PositiveCoefficient_eq]
  exact upstreamRecurrence n
