module

public import TriangleTrace.Branches

/-! Domination uniform in the height of the contour. The change of log speed
is nonnegative and grows to infinity. It gives a decaying exponential, while
the logarithms in the bracket cost at most a linear factor. -/

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology

namespace TriangleTrace

variable {a b c x y : ℝ}

private def drop (a b c x t : ℝ) :=
  log (scWeight a b c x) - (logF a b c (liftPoint x t)).re

private lemma drop_ge (h : Angles a b c) (hx : x ≠ 0) (hx' : x ≠ 1) (t : ℝ) :
    0 ≤ drop a b c x t ∧
    (1 - a) * (log ‖liftPoint x t‖ - log |x|) ≤ drop a b c x t := by
  have h₁ := sub_nonneg.mpr (log_le_log (abs_pos.mpr hx)
    (show |x| ≤ ‖liftPoint x t‖ by simpa using Complex.abs_re_le_norm (liftPoint x t)))
  have h₂ := sub_nonneg.mpr (log_le_log (abs_pos.mpr (sub_ne_zero.mpr hx'.symm))
    (show |1 - x| ≤ ‖1 - liftPoint x t‖ by simpa using Complex.abs_re_le_norm (1 - liftPoint x t)))
  have he : (1 - a) * (log ‖liftPoint x t‖ - log |x|) ≤ drop a b c x t := by
    simp only [drop, logF, scWeight, log_exp, logFactors, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.log_re, sub_zero, zero_mul]
    linear_combination mul_nonneg (sub_nonneg.mpr h.swap.first.2.le) h₂
  exact ⟨(mul_nonneg (sub_nonneg.mpr h.first.2.le) h₁).trans he, he⟩

private lemma drop_top (h : Angles a b c) (hx : x ≠ 0) (hx' : x ≠ 1) :
    Tendsto (drop a b c x) atTop atTop := by
  have ht : Tendsto (fun t => ‖liftPoint x t‖) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun t => ?_) tendsto_id
    simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (liftPoint x t))
  refine tendsto_atTop_mono (fun t => (drop_ge h hx hx' t).2) ?_
  apply Tendsto.const_mul_atTop (sub_pos.mpr h.first.2)
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp ht)

private lemma damped {u v w : ℝ} {f : ℝ → ℂ} {r : ℝ → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 < w) (hr : ∀ t, 0 ≤ r t) (ht : Tendsto r atTop atTop)
    (hb : ∀ t, ‖f t‖ ≤ w * exp (-r t) * (u + v * r t)) :
    (∀ t, ‖f t‖ ≤ w * (u + v)) ∧ Tendsto f atTop (𝓝 0) := by
  have he (t : ℝ) : ‖f t‖ ≤ w * (u * exp (-r t) + v * (r t * exp (-r t))) :=
    (hb t).trans_eq (by ring)
  constructor
  · intro t
    refine (he t).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_right hu (exp_le_one_iff.mpr (neg_nonpos.mpr (hr t))))
      (mul_le_of_le_one_right hv ?_)) hw.le)
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    linarith [add_one_le_exp (r t)]
  · apply squeeze_zero_norm' (Eventually.of_forall he)
    have ht₁ := tendsto_exp_neg_atTop_nhds_zero.comp ht
    have ht₂ := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
    simpa [Function.comp_def] using ((ht₁.const_mul u).add (ht₂.const_mul v)).const_mul w

private lemma derivative_norm (a b c x t : ℝ) :
    ‖Complex.exp (logF a b c (liftPoint x t))‖ = scWeight a b c x * exp (-drop a b c x t) := by
  rw [Complex.norm_exp, drop, scWeight, log_exp, ← exp_add]
  congr 1
  ring

lemma derivative_bound (h : Angles a b c) (hx : x ≠ 0) (hx' : x ≠ 1) :
    (∀ t, ‖Complex.exp (logF a b c (liftPoint x t))‖ ≤ scWeight a b c x) ∧
    Tendsto (fun t => Complex.exp (logF a b c (liftPoint x t))) atTop (𝓝 0) := by
  have hn := derivative_norm a b c x
  refine ⟨fun t => (hn t).trans_le (mul_le_of_le_one_right (weight_pos ..).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (drop_ge h hx hx' t).1))), ?_⟩
  apply squeeze_zero_norm (fun t => (hn t).le)
  simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (drop_top h hx hx')).const_mul
    (scWeight a b c x)

private lemma phase_bound (h : Angles a b c) (y : ℝ) (z : ℂ) :
    |(analyticBracket a b c y z).im| ≤ 2 * π := by
  have hb {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (w : ℂ) : |(u - 1) * w.arg| ≤ π := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [hu.1],
      by linarith [hu.2]⟩)).trans (Complex.abs_arg_le_pi w)
  have ha := abs_le.mp (hb h.first z)
  have hv := abs_le.mp (hb h.swap.first (1 - z))
  have hz := abs_le.mp (Complex.abs_arg_le_pi (z - y))
  simp [analyticBracket, logF, Complex.log_im, abs_le]
  constructor <;> linarith

private def upper (a b c y x : ℝ) := log (|x| + |y|) +
  (log (scWeight a b c x) + log (scWeight a b c y)) / 2

/-- Replace `|x-y|` by `|x|+|y|` for an upper bound. In a small interval
around y the replacement is bounded; outside it the ratio is bounded. -/
private lemma upper_bound (a b c : ℝ) (hy : y ≠ 0) (hy' : y ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ y, upper a b c y x ≤ |lineKernel (scWeight a b c) (x,y)| + C := by
  have h₁ := abs_pos.mpr hy
  have h₂ := abs_pos.mpr (sub_ne_zero.mpr hy'.symm)
  have hc : ContinuousAt (upper a b c y) y := by
    unfold upper
    simp only [scWeight, log_exp, logFactors]
    fun_prop (disch := positivity)
  have hu := hc.eventually_lt continuousAt_const (lt_add_one (upper a b c y y))
  obtain ⟨δ, hd, hd'⟩ := Metric.eventually_nhds_iff.mp hu
  let R := 1 + 2 * |y| / δ
  have hr : 0 < R := by unfold R; positivity
  refine ⟨|upper a b c y y| + 1 + |log R|, by positivity, fun x hx => ?_⟩
  rcases lt_or_ge |x - y| δ with hl | hg
  · have hl' := hd' (show dist x y < δ by rwa [Real.dist_eq])
    linarith [le_abs_self (upper a b c y y), abs_nonneg (log R),
      abs_nonneg (lineKernel (scWeight a b c) (x,y))]
  · have ht : |x| + |y| ≤ |x - y| * R := by
      have hm := mul_le_mul_of_nonneg_right hg (show 0 ≤ 2 * |y| / δ by positivity)
      rw [mul_div_cancel₀ _ hd.ne'] at hm
      have he := abs_add_le (x - y) y
      rw [sub_add_cancel] at he
      unfold R
      linarith
    have hh := log_le_log (by positivity) ht
    rw [log_mul (hd.trans_le hg).ne' hr.ne'] at hh
    have he := le_abs_self (lineKernel (scWeight a b c) (x,y))
    rw [kernel_expand a b c hx] at he ⊢
    rw [upper]
    linarith [abs_nonneg (upper a b c y y), le_abs_self (log R)]

private lemma bracket_bound (h : Angles a b c) (hx : x ≠ 0) (hx' : x ≠ 1) (hxy : x ≠ y)
    {C : ℝ} (hC : 0 ≤ C) (hu : upper a b c y x ≤ |lineKernel (scWeight a b c) (x,y)| + C)
    (t : ℝ) : ‖analyticBracket a b c y (liftPoint x t)‖ ≤
      |lineKernel (scWeight a b c) (x,y)| + C + 2 * π + (1 / (1 - a) + 1 / 2) * drop a b c x t := by
  have hx₀ := abs_pos.mpr hx
  have hy₀ := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hxz : |x| ≤ ‖liftPoint x t‖ := by simpa using Complex.abs_re_le_norm (liftPoint x t)
  have hyz : |x-y| ≤ ‖liftPoint x t - y‖ := by simpa using Complex.abs_re_le_norm (liftPoint x t - y)
  have ht : ‖liftPoint x t - y‖ ≤ ‖liftPoint x t‖ / |x| * (|x| + |y|) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, mul_add, div_mul_cancel₀ _ hx₀.ne']
    exact add_le_add_right (le_mul_of_one_le_left (abs_nonneg _) ((one_le_div hx₀).mpr hxz)) _
  have hl := log_le_log hy₀ hyz
  have hm := log_le_log (hy₀.trans_le hyz) ht
  have hz := hx₀.trans_le hxz
  rw [log_mul (by positivity) (by positivity), log_div hz.ne' hx₀.ne'] at hm
  obtain ⟨hr, hr'⟩ := drop_ge h hx hx' t
  have ha := sub_pos.mpr h.first.2
  have hr₁ : log ‖liftPoint x t‖ - log |x| ≤ 1 / (1 - a) * drop a b c x t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha, mul_comm]
    exact hr'
  have hr₂ := mul_nonneg (one_div_pos.mpr ha).le hr
  have hb := phase_bound h y (liftPoint x t)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_of_le_sub_right ?_)
  apply abs_le.mpr
  have hh := neg_le_abs (lineKernel (scWeight a b c) (x,y))
  rw [upper] at hu
  rw [kernel_expand a b c hxy] at hh hu ⊢
  simp [analyticBracket, Complex.log_re, -one_div, -Real.log_abs] at hb ⊢
  unfold drop at hr hr₁ hr₂ ⊢
  constructor <;> linarith

/-- One integrable bound works at every height whenever the original slice
`K(·,y)` is integrable against arclength. -/
lemma integrand_bound (h : Angles a b c) (hy : y ≠ 0) (hy' : y ≠ 1) :
    ∃ C : ℝ, ∀ x, x ≠ 0 → x ≠ 1 → x ≠ y →
    (∀ t, ‖integrand a b c y (liftPoint x t)‖ ≤
      scWeight a b c x * (|lineKernel (scWeight a b c) (x,y)| + C)) ∧
    Tendsto (fun t => integrand a b c y (liftPoint x t)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hu⟩ := upper_bound a b c hy hy'
  refine ⟨C + 2 * π + (1 / (1 - a) + 1 / 2), fun x hx hx' hxy => ?_⟩
  have ha := sub_pos.mpr h.first.2
  rw [← add_assoc, ← add_assoc _ C]
  apply damped (by positivity) (by positivity) (weight_pos a b c x)
    (fun t => (drop_ge h hx hx' t).1) (drop_top h hx hx')
  intro t
  rw [integrand, norm_mul, derivative_norm]
  exact mul_le_mul_of_nonneg_left (bracket_bound h hx hx' hxy hC (hu x hxy) t)
    (mul_pos (weight_pos ..) (exp_pos _)).le

end TriangleTrace
