import Bounded.BoxHeat
import Bounded.Common
import Bounded.Compare
import Bounded.Contact
import Bounded.Displace
import Bounded.Drift
import Bounded.Entropy
import Bounded.Exit
import Bounded.Frame
import Bounded.GeneralScale
import Bounded.Index
import Bounded.InitialProof
import Bounded.NoEscape
import Bounded.OppositeScale
import Bounded.PointBalance
import Bounded.Regular
import Bounded.SmallMove
import Bounded.SparseStep
import Bounded.Weight
import Bounded.WronskianSize
import Contour.Balance
import Match.Late
import Two.Alone
import Two.CloseBoth
import Two.Compare
import Two.Energy
import Two.Exact
import Two.Final
import Two.Finish
import Two.Laplace
import Two.Last
import Two.Lens
import Two.Local
import Two.Paper
import Two.Params
import Two.Pure
import Two.Quiet
import Two.Ratio
import Two.Rival
import Two.Second
import Two.Segment
import Two.Share
import Two.Sharp
import Two.Shift
import Two.Slow
import Two.Slower
import Two.Speed
import Two.Tails
import Two.Three
import Two.Unique
import Two.Wave
import Two.Zero

/-! The axioms of every declaration in the table of the article. -/

#print axioms MMSE.bounded_inputs
#print axioms MMSE.bounded_separate
#print axioms MMSE.Symm.paired_trace
#print axioms MMSE.Bounded.Tilt.Halves.exists_balance
#print axioms MMSE.Bounded.Tilt.Balance.tendsto_shift_div
#print axioms MMSE.Bounded.Tilt.Balance.tendsto_spread
#print axioms MMSE.Bounded.Tilt.Balance.integrable_spread
#print axioms MMSE.Two.rates
#print axioms MMSE.Bounded.Tilt.hasDerivAt_mean_abs
#print axioms MMSE.Two.mass_rate
#print axioms MMSE.Two.spread_next
#print axioms MMSE.Bounded.Tilt.Balance.frame_near
#print axioms MMSE.Two.local_zero
#print axioms MMSE.Bounded.Tilt.Ends.weight_near
#print axioms MMSE.Bounded.Tilt.Ends.index
#print axioms MMSE.Symm.late
#print axioms MMSE.Article.matching
#print axioms MMSE.Article.coincide
#print axioms MMSE.Bounded.local_representation
#print axioms MMSE.Bounded.exists_displacement
#print axioms MMSE.Bounded.exists_general
#print axioms MMSE.Bounded.exists_opposite
#print axioms MMSE.Bounded.sized_slice
#print axioms MMSE.Bounded.exists_exit
#print axioms MMSE.Bounded.exists_small_im
#print axioms MMSE.Bounded.exists_stay
#print axioms MMSE.Bounded.exists_bound
#print axioms MMSE.Bounded.exists_box
#print axioms MMSE.Bounded.lag_spread
#print axioms MMSE.Bounded.exists_sparse_step
#print axioms MMSE.Bounded.Tilt.entropy_le
#print axioms MMSE.Bounded.volume_badHeights_le
#print axioms MMSE.Bounded.Tilt.Balance.initial
#print axioms MMSE.Two.params_close
#print axioms MMSE.Two.shift_close
#print axioms MMSE.Two.heat_sub
#print axioms MMSE.Two.peak_sub
#print axioms MMSE.Two.eq_of_tr
#print axioms MMSE.Two.exists_diff_zero
#print axioms MMSE.Two.seg_flow
#print axioms MMSE.Two.Flow.one_mode
#print axioms MMSE.Two.Flow.winner_size
#print axioms MMSE.Two.Flow.slower
#print axioms MMSE.Two.Pair.rival
#print axioms MMSE.Two.disc_of_energy
#print axioms MMSE.Two.small_disc
#print axioms MMSE.Two.small_grow
#print axioms MMSE.Two.Pair.hush
#print axioms MMSE.Two.Pair.meet
#print axioms MMSE.Two.Pair.zeros
#print axioms MMSE.Two.tied_small
#print axioms MMSE.Two.integral_level_eq_zero
#print axioms MMSE.Two.no_pure_energy
#print axioms MMSE.Two.Pair.alone
#print axioms MMSE.Two.third_small
#print axioms MMSE.Two.spread_slow
#print axioms MMSE.Two.spread_wide
#print axioms MMSE.Two.second
#print axioms MMSE.Two.sharp_zero
#print axioms MMSE.Two.Won.profile
#print axioms MMSE.Two.Fine.rate
#print axioms MMSE.Two.near_segment
#print axioms MMSE.Two.Won.near_bound
#print axioms MMSE.Two.Won.compare
#print axioms MMSE.Two.Won.log_at
#print axioms MMSE.Two.Won.same_ratio
#print axioms MMSE.Two.no_tail
#print axioms MMSE.Two.finish
