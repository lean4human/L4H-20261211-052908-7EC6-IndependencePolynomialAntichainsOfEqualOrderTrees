import Target
import StemConstruction

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, StemAntichain.full_eq_powerset] using
    StemAntichain.rooted_antichains
