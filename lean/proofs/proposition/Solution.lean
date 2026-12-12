import Target
import SunWitness28

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  SunSum.cutoff28_disproves SunSum.witness28_prefix
