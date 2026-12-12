import C4LogCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace UnifiedPSD.C4PowerCertificate
open RationalPowerBounds C4LogCertificate
noncomputable section

def lower_small_lo : ℝ := (702682011122851855731997715908163 / 4000000000000000000000000000000000 : ℝ)
def lower_small_hi : ℝ := (17567050278071296393299942897734473 / 100000000000000000000000000000000000 : ℝ)

theorem lower_small_bounds : lower_small_lo ≤ q0 ^ (2457914286470267 / 2000000000000000 : ℝ) ∧
    q0 ^ (2457914286470267 / 2000000000000000 : ℝ) ≤ lower_small_hi := by
  have h := power_bounds_of_log_interval q0 (2457914286470267 / 2000000000000000 : ℝ) logLo0 logHi0
    (35577970695523014145976712973177077 / 6250000000000000000000000000000000 : ℝ) (284623765564184113167813703785909111 / 50000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q0]) (by norm_num) (by norm_num [logLo0])
    log_interval_0.1 log_interval_0.2
    (by norm_num [logLo0, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi0, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi0])
  constructor
  · exact le_trans (by norm_num [lower_small_lo]) h.1
  · exact le_trans h.2 (by norm_num [lower_small_hi])
def lower_large_lo : ℝ := (71037924553303126756152468977894277 / 100000000000000000000000000000000000 : ℝ)
def lower_large_hi : ℝ := (1775948113832578168903811724447357 / 2500000000000000000000000000000000 : ℝ)

theorem lower_large_bounds : lower_large_lo ≤ q1 ^ (2457914286470267 / 2000000000000000 : ℝ) ∧
    q1 ^ (2457914286470267 / 2000000000000000 : ℝ) ≤ lower_large_hi := by
  have h := power_bounds_of_log_interval q1 (2457914286470267 / 2000000000000000 : ℝ) logLo1 logHi1
    (28153975676742991918534089669759431 / 20000000000000000000000000000000000 : ℝ) (70384939191857479796335224174398579 / 50000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q1]) (by norm_num) (by norm_num [logLo1])
    log_interval_1.1 log_interval_1.2
    (by norm_num [logLo1, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi1, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi1])
  constructor
  · exact le_trans (by norm_num [lower_large_lo]) h.1
  · exact le_trans h.2 (by norm_num [lower_large_hi])
def left_derivative_small_lo : ℝ := (578596616681552728087215416085653 / 800000000000000000000000000000000 : ℝ)
def left_derivative_small_hi : ℝ := (36162288542597045505450963505364971 / 50000000000000000000000000000000000 : ℝ)

theorem left_derivative_small_bounds : left_derivative_small_lo ≤ q2 ^ (114478571617567 / 500000000000000 : ℝ) ∧
    q2 ^ (114478571617567 / 500000000000000 : ℝ) ≤ left_derivative_small_hi := by
  have h := power_bounds_of_log_interval q2 (114478571617567 / 500000000000000 : ℝ) logLo2 logHi2
    (138265585545292426962672882746629517 / 100000000000000000000000000000000000 : ℝ) (13826558554529242696267288274667409 / 10000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q2]) (by norm_num) (by norm_num [logLo2])
    log_interval_2.1 log_interval_2.2
    (by norm_num [logLo2, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi2, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi2])
  constructor
  · exact le_trans (by norm_num [left_derivative_small_lo]) h.1
  · exact le_trans h.2 (by norm_num [left_derivative_small_hi])
def left_small_lo : ℝ := (3513410055614256562824672040847367 / 20000000000000000000000000000000000 : ℝ)
def left_small_hi : ℝ := (17567050278071282814123360204267233 / 100000000000000000000000000000000000 : ℝ)

theorem left_small_bounds : left_small_lo ≤ q2 ^ (614478571617567 / 500000000000000 : ℝ) ∧
    q2 ^ (614478571617567 / 500000000000000 : ℝ) ≤ left_small_hi := by
  have h := power_bounds_of_log_interval q2 (614478571617567 / 500000000000000 : ℝ) logLo2 logHi2
    (569247531128368666359001969409282847 / 100000000000000000000000000000000000 : ℝ) (569247531128368666359001969410267837 / 100000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q2]) (by norm_num) (by norm_num [logLo2])
    log_interval_2.1 log_interval_2.2
    (by norm_num [logLo2, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi2, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi2])
  constructor
  · exact le_trans (by norm_num [left_small_lo]) h.1
  · exact le_trans h.2 (by norm_num [left_small_hi])
def left_derivative_large_lo : ℝ := (46913987445277155299123928375742361 / 50000000000000000000000000000000000 : ℝ)
def left_derivative_large_hi : ℝ := (23456993722638577649561964187871181 / 25000000000000000000000000000000000 : ℝ)

theorem left_derivative_large_bounds : left_derivative_large_lo ≤ q3 ^ (114478571617567 / 500000000000000 : ℝ) ∧
    q3 ^ (114478571617567 / 500000000000000 : ℝ) ≤ left_derivative_large_hi := by
  have h := power_bounds_of_log_interval q3 (114478571617567 / 500000000000000 : ℝ) logLo3 logHi3
    (106578022297342611576216729330073041 / 100000000000000000000000000000000000 : ℝ) (53289011148671305788108364665036521 / 50000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q3]) (by norm_num) (by norm_num [logLo3])
    log_interval_3.1 log_interval_3.2
    (by norm_num [logLo3, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi3, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi3])
  constructor
  · exact le_trans (by norm_num [left_derivative_large_lo]) h.1
  · exact le_trans h.2 (by norm_num [left_derivative_large_hi])
def right_derivative_small_lo : ℝ := (18081144271298522753066358332167289 / 25000000000000000000000000000000000 : ℝ)
def right_derivative_small_hi : ℝ := (72324577085194091012265433328692473 / 100000000000000000000000000000000000 : ℝ)

theorem right_derivative_small_bounds : right_derivative_small_lo ≤ q4 ^ (114478571617567 / 500000000000000 : ℝ) ∧
    q4 ^ (114478571617567 / 500000000000000 : ℝ) ≤ right_derivative_small_hi := by
  have h := power_bounds_of_log_interval q4 (114478571617567 / 500000000000000 : ℝ) logLo4 logHi4
    (138265585545292426960066216976213431 / 100000000000000000000000000000000000 : ℝ) (34566396386323106740016554244064501 / 25000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q4]) (by norm_num) (by norm_num [logLo4])
    log_interval_4.1 log_interval_4.2
    (by norm_num [logLo4, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi4, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi4])
  constructor
  · exact le_trans (by norm_num [right_derivative_small_lo]) h.1
  · exact le_trans h.2 (by norm_num [right_derivative_small_hi])
def right_small_lo : ℝ := (17567050278071282815901036317043023 / 100000000000000000000000000000000000 : ℝ)
def right_small_hi : ℝ := (878352513903564140795051815853671 / 5000000000000000000000000000000000 : ℝ)

theorem right_small_bounds : right_small_lo ≤ q4 ^ (614478571617567 / 500000000000000 : ℝ) ∧
    q4 ^ (614478571617567 / 500000000000000 : ℝ) ≤ right_small_hi := by
  have h := power_bounds_of_log_interval q4 (614478571617567 / 500000000000000 : ℝ) logLo4 logHi4
    (71155941391046083287674707935941493 / 12500000000000000000000000000000000 : ℝ) (569247531128368666301397663488516933 / 100000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q4]) (by norm_num) (by norm_num [logLo4])
    log_interval_4.1 log_interval_4.2
    (by norm_num [logLo4, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi4, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi4])
  constructor
  · exact le_trans (by norm_num [right_small_lo]) h.1
  · exact le_trans h.2 (by norm_num [right_small_hi])
def right_derivative_large_lo : ℝ := (46913987445277155298840183113369737 / 50000000000000000000000000000000000 : ℝ)
def right_derivative_large_hi : ℝ := (23456993722638577649420091556684869 / 25000000000000000000000000000000000 : ℝ)

theorem right_derivative_large_bounds : right_derivative_large_lo ≤ q5 ^ (114478571617567 / 500000000000000 : ℝ) ∧
    q5 ^ (114478571617567 / 500000000000000 : ℝ) ≤ right_derivative_large_hi := by
  have h := power_bounds_of_log_interval q5 (114478571617567 / 500000000000000 : ℝ) logLo5 logHi5
    (106578022297342611576861334714238893 / 100000000000000000000000000000000000 : ℝ) (53289011148671305788430667357119447 / 50000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q5]) (by norm_num) (by norm_num [logLo5])
    log_interval_5.1 log_interval_5.2
    (by norm_num [logLo5, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi5, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi5])
  constructor
  · exact le_trans (by norm_num [right_derivative_large_lo]) h.1
  · exact le_trans h.2 (by norm_num [right_derivative_large_hi])
def upper_large_lo : ℝ := (71037924553303118363996299037211247 / 100000000000000000000000000000000000 : ℝ)
def upper_large_hi : ℝ := (56830339642642494691197039229769 / 80000000000000000000000000000000 : ℝ)

theorem upper_large_bounds : upper_large_lo ≤ q3 ^ (614478571617567 / 500000000000000 : ℝ) ∧
    q3 ^ (614478571617567 / 500000000000000 : ℝ) ≤ upper_large_hi := by
  have h := power_bounds_of_log_interval q3 (614478571617567 / 500000000000000 : ℝ) logLo3 logHi3
    (140769878383714976222700264792274967 / 100000000000000000000000000000000000 : ℝ) (14076987838371497622270026479227497 / 10000000000000000000000000000000000 : ℝ) 40
    (by norm_num [q3]) (by norm_num) (by norm_num [logLo3])
    log_interval_3.1 log_interval_3.2
    (by norm_num [logLo3, expSeries, Finset.sum_range_succ])
    (by norm_num [logHi3, expSeriesUpper, expSeries, Finset.sum_range_succ])
    (by norm_num) (by norm_num [logHi3])
  constructor
  · exact le_trans (by norm_num [upper_large_lo]) h.1
  · exact le_trans h.2 (by norm_num [upper_large_hi])

end
end UnifiedPSD.C4PowerCertificate
