module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Cauchy's theorem with an integrable majorant, as an alternative to
indenting at boundary singularities. The vertical integral from height h
to k is an L¹ primitive of the difference of the two horizontal integrands. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Complex (I)
open scoped Topology Interval

namespace TriangleTrace

def liftPoint (x t : ℝ) : ℂ := x + t * I

@[simp] lemma lift_re (x t : ℝ) : (liftPoint x t).re = x := by simp [liftPoint]
@[simp] lemma lift_im (x t : ℝ) : (liftPoint x t).im = t := by simp [liftPoint]

variable {G : ℂ → ℂ} {M : ℝ → ℝ} {B : ℝ → ℂ}

lemma horizontal_cont (hg : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ G z)
    (t : ℝ) (ht : 0 < t) : Continuous (fun x => G (liftPoint x t)) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    (hg (liftPoint x t) (by simpa using ht)).continuousAt.comp (f := fun u => liftPoint u t) ?_
  unfold liftPoint
  fun_prop

lemma horizontal_shift (hg : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ G z) (hm : Integrable M)
    (hb : ∀ᵐ x, ∀ t, 0 < t → ‖G (liftPoint x t)‖ ≤ M x) {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    (∫ x, G (liftPoint x k)) = (∫ x, G (liftPoint x h)) ∧
    ∀ x, (∫ u in Iic x, G (liftPoint u k)) - (∫ u in Iic x, G (liftPoint u h)) =
      I • ∫ t in h..k, G (liftPoint x t) := by
  let F (t x : ℝ) := G (liftPoint x t)
  let V (x : ℝ) := I • ∫ t in h..k, F t x
  have hi (t : ℝ) (ht : 0 < t) : Integrable (F t) :=
    hm.mono' (horizontal_cont hg t ht).aestronglyMeasurable (hb.mono fun _ hx => hx t ht)
  have hd (x : ℝ) : HasDerivAt V (F k x - F h x) x := by
    have he : V = fun u => V 0 + (∫ x in (0 : ℝ)..u, F k x) - ∫ x in (0 : ℝ)..u, F h x := by
      funext u
      have g := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
        (liftPoint 0 h) (liftPoint u k) (by
          intro z hz
          apply (hg z _).differentiableWithinAt
          exact lt_of_lt_of_le (lt_min hh hk) (by simpa using hz.2.1))
      simp only [lift_re, lift_im] at g
      unfold V F liftPoint
      linear_combination g
    rw [he]
    have der (t : ℝ) (ht : 0 < t) : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, F t x) (F t x) x :=
      intervalIntegral.integral_hasDerivAt_right (hi t ht).intervalIntegrable
        (horizontal_cont hg t ht).stronglyMeasurable.stronglyMeasurableAtFilter
        (horizontal_cont hg t ht).continuousAt
    exact ((der k hk).const_add _).sub (der h hh)
  have iv : Integrable V := by
    have hv := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
    refine (hm.mul_const |k - h|).mono' hv.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    unfold V
    rw [norm_smul, Complex.norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
      hx t ((lt_min hh hk).trans ht.1)
  have ider := (hi k hk).sub (hi h hh)
  refine ⟨sub_eq_zero.mp ((integral_sub (hi k hk) (hi h hh)).symm.trans
    (integral_eq_zero_of_hasDerivAt_of_integrable hd ider iv)), fun x => ?_⟩
  have hbot := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x)
    (fun y _ => hd y) ider.integrableOn iv.integrableOn
  rw [← integral_sub (hi k hk).integrableOn (hi h hh).integrableOn,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => hd y) ider.integrableOn hbot, sub_zero]

/-- Horizontal integrals are constant, and tend to zero at infinite height.
Thus the integral of the almost-everywhere boundary values vanishes. -/
theorem boundary_zero (hg : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ G z)
    (hm : Integrable M) (hb : ∀ᵐ x, ∀ t, 0 < t → ‖G (liftPoint x t)‖ ≤ M x)
    (ht : ∀ᵐ x, Tendsto (fun t => G (liftPoint x t)) atTop (𝓝 0))
    (h₀ : ∀ᵐ x, Tendsto (fun t => G (liftPoint x t)) (𝓝[>] 0) (𝓝 (B x))) :
    (∫ x, B x) = 0 := by
  have limit (l : Filter ℝ) [l.IsCountablyGenerated] [l.NeBot] (hl : ∀ᶠ t in l, 0 < t)
      (b : ℝ → ℂ) (h : ∀ᵐ x, Tendsto (fun t => G (liftPoint x t)) l (𝓝 (b x))) :
      (∫ x, b x) = ∫ x, G (liftPoint x 1) := by
    have hd := tendsto_integral_filter_of_dominated_convergence
      (F := fun t x => G (liftPoint x t)) M
      (hl.mono fun t tpos => (horizontal_cont hg t tpos).aestronglyMeasurable)
      (hl.mono fun t tpos => hb.mono fun _ hx => hx t tpos) hm h
    exact tendsto_nhds_unique hd (tendsto_const_nhds.congr'
      (hl.mono fun _ hp => (horizontal_shift hg hm hb hp zero_lt_one).1))
  rw [limit (𝓝[>] 0) self_mem_nhdsWithin B h₀, ← limit atTop (eventually_gt_atTop 0) (fun _ => 0) ht,
    integral_zero]

end TriangleTrace
