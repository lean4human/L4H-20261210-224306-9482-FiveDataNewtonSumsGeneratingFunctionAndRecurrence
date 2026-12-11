-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop,
    a301420PositiveSeries, a301420PositiveCoefficient, a301420LiteralCoefficient,
    a301420Multiplicities, a301420Degree, a301420Count, a301420Recurrence,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.positiveSeries,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.positiveCoefficient,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.literalCoefficient,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.multiplicities,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.degree,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.count,
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.recurrence] using
    D5.S3.Combinatorics.PowerSeries.PositiveNewtonSums.result
