module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries

/-! The real Gamma contribution to the relative trace. We derive the trigamma series
from log-convexity and the recurrence, and its reflection identity from Euler's formula. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology

namespace TriangleTrace

def psi : ℝ → ℝ := deriv (log ∘ Gamma)

def tri (x : ℝ) : ℝ := ∑' n : ℕ, 1 / (n + x) ^ 2

def f (x : ℝ) : ℝ := (x - 1 / 2) * psi x - log (Gamma x)

def slope (x : ℝ) : ℝ := (x - 1 / 2) * tri x

lemma logGamma_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt (log ∘ Gamma) (psi x) x :=
  ((hasDerivAt_Gamma_of_pos hx).log (Gamma_pos_of_pos hx).ne').differentiableAt.hasDerivAt

private lemma psi_mono : MonotoneOn psi (Ioi 0) :=
  convexOn_log_Gamma.monotoneOn_deriv fun _ hx => (logGamma_deriv hx).differentiableAt

private lemma psi_step {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  have h := (logGamma_deriv (show 0 < x + 1 by linarith)).comp x
    ((hasDerivAt_id' x).add_const 1)
  have k := (logGamma_deriv hx).add ((hasDerivAt_id' x).log hx.ne')
  rw [mul_one] at h
  refine h.unique (k.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hx] with y hy
  simp only [Function.comp_apply, Pi.add_apply, Gamma_add_one (ne_of_gt hy),
    log_mul (ne_of_gt hy) (Gamma_pos_of_pos hy).ne', add_comm]

private lemma psi_sum {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (k + x) = psi (n + x) - psi x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_right_comm (n : ℝ) 1 x,
      psi_step (show 0 < (n : ℝ) + x by positivity)]
    ring

private lemma tri_summable (x : ℝ) : Summable (fun n : ℕ => 1 / (n + x) ^ 2) := by
  simpa only [rpow_two, sq_abs] using
    (summable_one_div_nat_add_rpow x 2).mpr (by norm_num)

private def diffTerm (n : ℕ) (x : ℝ) := 1 / ((n : ℝ) + 1) - 1 / (n + x)

private lemma psi_series {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    psi x = (∑' n : ℕ, diffTerm n x) + psi 1 := by
  obtain ⟨hx, hx'⟩ := hx
  have hsum : Summable (fun n : ℕ => diffTerm n x) := by
    apply Summable.of_norm_bounded (tri_summable x)
    intro n
    have h : (0 : ℝ) < n + x := by positivity
    have j : (n : ℝ) + x ≤ n + 1 := by linarith
    rw [diffTerm, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le h j))]
    have hid : -(1 / ((n : ℝ) + 1) - 1 / (n + x)) =
        (1 - x) / ((n + 1) * (n + x)) := by field_simp; ring
    rw [hid, sq]
    gcongr
    linarith
  have he : Tendsto (fun n : ℕ => psi (n + 1) - psi (n + x)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + x) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right hx.le) tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp ht) (fun n => ?_) (fun n => ?_)
    · exact sub_nonneg.mpr (psi_mono (by simp; positivity) (by simp; positivity) (by linarith))
    · have h := psi_mono (show (n : ℝ) + 1 ∈ Ioi (0 : ℝ) by simp; positivity)
        (show (n : ℝ) + x + 1 ∈ Ioi (0 : ℝ) by simp; positivity) (by linarith)
      rw [psi_step (show (0 : ℝ) < n + x by positivity), one_div] at h
      exact sub_le_iff_le_add'.mpr h
  have hd : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, diffTerm k x) atTop
      (𝓝 (psi x - psi 1)) := by
    have ht := he.add_const (psi x - psi 1)
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards with n
    simp only [diffTerm, Finset.sum_sub_distrib, psi_sum hx, psi_sum zero_lt_one]
    ring
  exact (sub_eq_iff_eq_add.mp (tendsto_nhds_unique hd hsum.hasSum.tendsto_sum_nat))

lemma psi_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt psi (tri x) x := by
  have pos := hx.1
  have h : HasDerivAt (fun y => ∑' n : ℕ, diffTerm n y) (tri x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (g := diffTerm)
      (g' := fun n y => 1 / (n + y) ^ 2) (t := Ioi (x / 2)) (y₀ := 1)
      (tri_summable (x / 2)) isOpen_Ioi isPreconnected_Ioi ?_ ?_ ?_ ?_ ?_
    · intro n y hy
      have : 0 < y := by linarith [mem_Ioi.mp hy]
      have hp : 0 < (n : ℝ) + y := by positivity
      unfold diffTerm
      simpa only [one_div, Pi.inv_def, neg_div, neg_neg] using
        (((hasDerivAt_id' y).const_add (n : ℝ)).inv hp.ne').const_sub (1 / ((n : ℝ) + 1))
    · intro n y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact (mem_Ioi.mp hy).le
    · exact mem_Ioi.mpr (by linarith [hx.2])
    · simp [diffTerm]
    · exact mem_Ioi.mpr (by linarith)
  apply (h.add_const (psi 1)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using psi_series hy

lemma f_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (slope x) x := by
  have h := (((hasDerivAt_id' x).sub_const (1 / 2)).mul (psi_deriv hx)).sub (logGamma_deriv hx.1)
  rw [one_mul, add_sub_cancel_left] at h
  exact h

lemma sin_angle_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1) (mul_lt_of_lt_one_right pi_pos hx.2)

lemma psi_reflect {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    psi x - psi (1 - x) = -(π * cos (π * x)) / sin (π * x) := by
  have hl := (logGamma_deriv hx.1).add ((logGamma_deriv (sub_pos.mpr hx.2)).comp x
    ((hasDerivAt_id' x).const_sub 1))
  have hr := (((hasDerivAt_id' x).const_mul π).sin.log (sin_angle_pos hx).ne').const_sub (log π)
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [Function.comp_apply, Pi.add_apply]
    rw [← log_mul (Gamma_pos_of_pos hy.1).ne' (Gamma_pos_of_pos (sub_pos.mpr hy.2)).ne',
      Gamma_mul_Gamma_one_sub, log_div pi_ne_zero (sin_angle_pos hy).ne']))
  simpa only [mul_one, one_mul, mul_neg, ← sub_eq_add_neg, neg_div, mul_comm π] using he

lemma tri_reflect {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    tri x + tri (1 - x) = π ^ 2 / sin (π * x) ^ 2 := by
  have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hl := (psi_deriv hx).sub ((psi_deriv hx').comp x ((hasDerivAt_id' x).const_sub 1))
  have h := (hasDerivAt_id' x).const_mul π
  have hr := (h.cos.const_mul π).neg.div h.sin (sin_angle_pos hx).ne'
  have he := hl.unique (hr.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using psi_reflect hy))
  simp only [Pi.neg_apply, mul_one, mul_neg, sub_neg_eq_add] at he
  rw [he]
  congr 1
  linear_combination π ^ 2 * sin_sq_add_cos_sq (π * x)

private def term (n : ℕ) (x : ℝ) := (x - 1 / 2) * (1 / (n + x) ^ 2)

private lemma term_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term n) ((n + 1 - x) / (n + x) ^ 3) x := by
  have hn : (n : ℝ) + x ≠ 0 := ne_of_gt (by positivity)
  have h := ((hasDerivAt_id' x).sub_const (1 / 2)).mul
    ((hasDerivAt_const x (1 : ℝ)).div (((hasDerivAt_id' x).const_add (n : ℝ)).pow 2)
      (pow_ne_zero _ hn))
  convert! h using 1
  simp only [Pi.div_apply, Pi.pow_apply]
  field_simp
  ring

private lemma term_shift (n : ℕ) {a b s : ℝ} (hb : 0 < b) (hba : b ≤ a) (hs : 0 ≤ s)
    (ha : a + s < 1) : term n (a + s) - term n (b + s) ≤ term n a - term n b := by
  let d := fun t => term n (a + t) - term n (b + t)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) s) : HasDerivAt d
      ((n + 1 - (a + t)) / (n + (a + t)) ^ 3 - (n + 1 - (b + t)) / (n + (b + t)) ^ 3) t := by
    have h := ((term_deriv n (show 0 < a + t by linarith [ht.1])).comp t
      ((hasDerivAt_id' t).const_add a)).sub ((term_deriv n (show 0 < b + t by linarith [ht.1])).comp t
      ((hasDerivAt_id' t).const_add b))
    simp only [mul_one] at h
    exact h
  have hm : AntitoneOn d (Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv, sub_nonpos]
    have ht₀ := ht'.1
    have hp : 0 ≤ (n : ℝ) + 1 - (b + t) := by linarith [ht'.2, Nat.cast_nonneg (α := ℝ) n]
    gcongr
  simpa only [d, add_zero] using hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs

/-- Moving both arguments to the right can only decrease the increment of `f'`.
The series comparison is termwise, so no third differentiation of log Γ is needed. -/
lemma slope_shift {a b s : ℝ} (hb : 0 < b) (hba : b ≤ a) (hs : 0 ≤ s) (ha : a + s < 1) :
    slope (a + s) - slope (b + s) ≤ slope a - slope b := by
  have h (x : ℝ) : HasSum (fun n => term n x) (slope x) :=
    (tri_summable x).hasSum.mul_left (x - 1 / 2)
  exact hasSum_le (fun n => term_shift n hb hba hs ha) ((h _).sub (h _)) ((h _).sub (h _))

end TriangleTrace
