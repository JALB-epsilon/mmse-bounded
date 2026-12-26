import Lean.Util.CollectAxioms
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
import Two.Sanity

/-! The axioms behind the article. The file does not compile if one of the declarations below depends
on an axiom other than the three standard ones, for example on `sorryAx`. -/

open Lean Elab Command

/-- The declarations in the table of the article. -/
def article : Array Name := #[
  ``MMSE.bounded_inputs,
  ``MMSE.bounded_separate,
  ``MMSE.Symm.paired_trace,
  ``MMSE.Bounded.Tilt.Halves.exists_balance,
  ``MMSE.Bounded.Tilt.Balance.tendsto_shift_div,
  ``MMSE.Bounded.Tilt.Balance.tendsto_spread,
  ``MMSE.Bounded.Tilt.Balance.integrable_spread,
  ``MMSE.Two.rates,
  ``MMSE.Bounded.Tilt.hasDerivAt_mean_abs,
  ``MMSE.Two.mass_rate,
  ``MMSE.Two.spread_next,
  ``MMSE.Article.frame_eq,
  ``MMSE.Article.zero_eq,
  ``MMSE.Bounded.Tilt.Ends.index,
  ``MMSE.Symm.late,
  ``MMSE.Article.matching,
  ``MMSE.Article.coincide,
  ``MMSE.Bounded.local_representation,
  ``MMSE.Bounded.exists_displacement,
  ``MMSE.Bounded.exists_general,
  ``MMSE.Bounded.exists_opposite,
  ``MMSE.Bounded.sized_slice,
  ``MMSE.Bounded.exists_exit,
  ``MMSE.Bounded.exists_small_im,
  ``MMSE.Bounded.exists_stay,
  ``MMSE.Bounded.exists_bound,
  ``MMSE.Bounded.exists_box,
  ``MMSE.Bounded.lag_spread,
  ``MMSE.Bounded.exists_sparse_step,
  ``MMSE.Article.relative_entropy_le,
  ``MMSE.Bounded.volume_badHeights_le,
  ``MMSE.Bounded.Tilt.Balance.initial,
  ``MMSE.Two.params_close,
  ``MMSE.Two.shift_close,
  ``MMSE.Article.heat_diff,
  ``MMSE.Two.peak_sub,
  ``MMSE.Two.eq_of_tr,
  ``MMSE.Two.exists_diff_zero,
  ``MMSE.Two.seg_flow,
  ``MMSE.Two.Flow.one_mode,
  ``MMSE.Two.Flow.winner_size,
  ``MMSE.Two.Flow.slower,
  ``MMSE.Two.Pair.rival,
  ``MMSE.Two.disc_of_energy,
  ``MMSE.Two.small_disc,
  ``MMSE.Two.small_grow,
  ``MMSE.Two.Pair.hush,
  ``MMSE.Two.Pair.meet,
  ``MMSE.Two.Pair.zeros,
  ``MMSE.Two.tied_small,
  ``MMSE.Two.integral_level_eq_zero,
  ``MMSE.Two.no_pure_energy,
  ``MMSE.Two.Pair.alone,
  ``MMSE.Two.third_small,
  ``MMSE.Two.spread_slow,
  ``MMSE.Two.spread_wide,
  ``MMSE.Two.second,
  ``MMSE.Two.sharp_zero,
  ``MMSE.Two.Won.profile,
  ``MMSE.Two.Fine.rate,
  ``MMSE.Two.near_segment,
  ``MMSE.Two.Won.near_bound,
  ``MMSE.Two.Won.compare,
  ``MMSE.Two.Won.log_at,
  ``MMSE.Two.Won.same_ratio,
  ``MMSE.Two.no_tail,
  ``MMSE.Two.finish]

/-- The theorems that test the statement, and the balance point. -/
def tests : Array Name := #[
  ``MMSE.exists_input,
  ``MMSE.error_zero,
  ``MMSE.Article.least_error, ``MMSE.Article.error_attained,
  ``MMSE.Article.exists_isBalance,
  ``MMSE.Article.IsBalance.unique,
  ``MMSE.Article.commonIndex_iff,
  ``MMSE.Two.exists_pair, ``MMSE.Two.Pair.track, ``MMSE.Two.Pair.fine, ``MMSE.Two.Pair.won]

/-- The three standard axioms. -/
def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let names := article ++ tests
  let (_, s) := ((names.forM CollectAxioms.collect).run (← getEnv)).run {}
  for a in s.axioms do
    unless standard.contains a do throwError "unexpected axiom {a}"
  logInfo m!"{names.size} declarations, axioms: {s.axioms}"

#print axioms MMSE.bounded_inputs
#print axioms MMSE.bounded_separate
