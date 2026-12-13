import RationalPowerBounds

/-! Rational proposals checked by the Lean kernel against real log/exp bounds. -/
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace UnifiedPSD.C4LogCertificate
open RationalPowerBounds
noncomputable section

def q0 : ℝ := (12144592465005591 / 50000000000000000 : ℝ)
def logLo0 : ℝ := (141513899932083115655089496939210281 / 100000000000000000000000000000000000 : ℝ)
def logHi0 : ℝ := (70756949966041557827544748469675539 / 50000000000000000000000000000000000 : ℝ)

theorem log_interval_0 : logLo0 ≤ -Real.log q0 ∧ -Real.log q0 ≤ logHi0 := by
  have h := neg_log_bounds q0 (by norm_num [q0]) (by norm_num [q0]) 70
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo0, q0, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi0, q0, logSeriesUpper, logSeries, Finset.sum_range_succ]
def q1 : ℝ := (37855407534994409 / 50000000000000000 : ℝ)
def logLo1 : ℝ := (27824916824612328476323698226171721 / 100000000000000000000000000000000000 : ℝ)
def logHi1 : ℝ := (13912458412306164238161849113085861 / 50000000000000000000000000000000000 : ℝ)

theorem log_interval_1 : logLo1 ≤ -Real.log q1 ∧ -Real.log q1 ≤ logHi1 := by
  have h := neg_log_bounds q1 (by norm_num [q1]) (by norm_num [q1]) 70
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo1, q1, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi1, q1, logSeriesUpper, logSeries, Finset.sum_range_succ]
def q2 : ℝ := (24289184930011180707 / 100000000000000000000 : ℝ)
def logLo2 : ℝ := (70756949966041560489223194505885487 / 50000000000000000000000000000000000 : ℝ)
def logHi2 : ℝ := (141513899932083120978446389011911771 / 100000000000000000000000000000000000 : ℝ)

theorem log_interval_2 : logLo2 ≤ -Real.log q2 ∧ -Real.log q2 ≤ logHi2 := by
  have h := neg_log_bounds q2 (by norm_num [q2]) (by norm_num [q2]) 70
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo2, q2, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi2, q2, logSeriesUpper, logSeries, Finset.sum_range_succ]
def q3 : ℝ := (75710815069988819293 / 100000000000000000000 : ℝ)
def logLo3 : ℝ := (6956229206153081692127391298209539 / 25000000000000000000000000000000000 : ℝ)
def logHi3 : ℝ := (27824916824612326768509565192838157 / 100000000000000000000000000000000000 : ℝ)

theorem log_interval_3 : logLo3 ≤ -Real.log q3 ∧ -Real.log q3 ≤ logHi3 := by
  have h := neg_log_bounds q3 (by norm_num [q3]) (by norm_num [q3]) 70
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo3, q3, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi3, q3, logSeriesUpper, logSeries, Finset.sum_range_succ]
def q4 : ℝ := (24289184930011180709 / 100000000000000000000 : ℝ)
def logLo4 : ℝ := (2830277998641662419404245432452819 / 2000000000000000000000000000000000 : ℝ)
def logHi4 : ℝ := (141513899932083120970212271622781747 / 100000000000000000000000000000000000 : ℝ)

theorem log_interval_4 : logLo4 ≤ -Real.log q4 ∧ -Real.log q4 ≤ logHi4 := by
  have h := neg_log_bounds q4 (by norm_num [q4]) (by norm_num [q4]) 70
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo4, q4, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi4, q4, logSeriesUpper, logSeries, Finset.sum_range_succ]
def q5 : ℝ := (75710815069988819291 / 100000000000000000000 : ℝ)
def logLo5 : ℝ := (222599334596898614169209565725639 / 800000000000000000000000000000000 : ℝ)
def logHi5 : ℝ := (6956229206153081692787798928926219 / 25000000000000000000000000000000000 : ℝ)

theorem log_interval_5 : logLo5 ≤ -Real.log q5 ∧ -Real.log q5 ≤ logHi5 := by
  have h := neg_log_bounds q5 (by norm_num [q5]) (by norm_num [q5]) 70
  constructor
  · refine le_trans ?_ h.1
    norm_num [logLo5, q5, logSeries, Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [logHi5, q5, logSeriesUpper, logSeries, Finset.sum_range_succ]

end
end UnifiedPSD.C4LogCertificate
