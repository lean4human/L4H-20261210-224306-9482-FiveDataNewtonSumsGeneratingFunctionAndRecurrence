-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums

open D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums
  (count degree multiplicities literalCoefficient positiveCoefficient positiveSeries recurrence result)

private theorem a301420PositiveCoefficient_eq (k : ℕ+) :
    a301420PositiveCoefficient k = positiveCoefficient k := by
  rfl

private theorem a301420PositiveSeries_eq : a301420PositiveSeries = positiveSeries := by
  ext n
  simp only [a301420PositiveSeries, positiveSeries, PowerSeries.coeff_mk]
  exact a301420PositiveCoefficient_eq _

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨a301420PositiveSeries_eq.trans result.1, ?_⟩
  have upstreamRecurrence := result.2
  unfold recurrence at upstreamRecurrence
  unfold a301420Recurrence
  intro n
  simp only [a301420PositiveCoefficient_eq]
  exact upstreamRecurrence n
