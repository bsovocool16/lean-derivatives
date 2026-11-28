import Margin
import Tax
open Margin
#print axioms Schedule.rates_total
#print axioms Schedule.rates_unique_off_boundary
#print axioms Schedule.floored_bounds
#print axioms Schedule.not_monotone
#print axioms Threshold.seq_sum
#print axioms Threshold.release_matters
#print axioms MTA.readings_ordered
#print axioms MSE.cftc_reads_three_days
#print axioms MSE.growing_lag
#print axioms CDM.cdmRate_sound
#print axioms CDM.cdm_postcondition_fails
#print axioms CSA.residual_iff
#print axioms CSA.full_needs_zero_im_mta
#print axioms Tax.Hedging.no_reverse_whipsaw
#print axioms Tax.Hedging.item_id_irrelevant
#print axioms Timing.late_us
#print axioms Timing.late_joint
#print axioms Timing.lny_gap
#print axioms Timing.patched_gap_bounded
#print axioms Exploits.no_good_convention
#print axioms Exploits.patched_drop_bounded
#print axioms Exploits.net_reading_unbounded
#print axioms Exploits.per_direction_caps
#print axioms Exploits.sma_unbounded
#print axioms Exploits.daily_resists
#print axioms Tax.DE.cliff
#print axioms Tax.DE.ramp_lipschitz
#print axioms Tax.DE.split_evades
#print axioms Tax.DE.net_ignores_accounts
#print axioms Tax.DE.concentrates
#print axioms Tax.DE.patched_sound
#print axioms Tax.DE.ordering_tie
