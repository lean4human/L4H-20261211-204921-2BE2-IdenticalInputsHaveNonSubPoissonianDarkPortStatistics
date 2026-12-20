import Target
import DarkPort

/-- The original dark-port moments include infinite moments in the extended nonnegative reals. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro weight state hweight hsum hstate
  change TwoBE2.darkMean weight state ^ 2 ≤ TwoBE2.darkFactorialMoment weight state
  exact TwoBE2.dark_port_moments weight state hweight hsum hstate
