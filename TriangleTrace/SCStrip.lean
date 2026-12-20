module

public import TriangleTrace.SCPrimitive
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! In the strip coordinate w = log(z/(1-z)), the derivative of the
primitive has phase in (-πb,πa), an interval of length less than π.
After one rotation, projection along every chord is strictly increasing. -/

@[expose] public section
noncomputable section
open Set Real
open Complex (I)

namespace TriangleTrace.SC

variable {a b c : ℝ} {z w : ℂ}

private def strip := {w : ℂ | w.im ∈ Ioo 0 π}
private def toUpper (w : ℂ) := Complex.exp w / (1 + Complex.exp w)

private lemma ne_zero (hz : 0 < z.im) : z ≠ 0 := fun he => by simp [he] at hz

private lemma ne_one (hz : 0 < z.im) : 1 - z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he] at hz
  simp at hz

private lemma from_upper (hz : 0 < z.im) : ∃ w ∈ strip, toUpper w = z := by
  have hp : 0 < (z / (1 - z)).im := by
    rw [Complex.div_im, ← sub_div, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (ne_one hz))
  have hq := ne_zero hp
  refine ⟨Complex.log (z / (1 - z)), ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.log_im]
    exact lt_of_le_of_ne' (Complex.arg_nonneg_iff.mpr hp.le) fun h =>
      hp.ne' (Complex.arg_eq_zero_iff.mp h).2
  · rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.mpr (.inr hp.ne')
  · have he : 1 + z / (1 - z) = 1 / (1 - z) := by
      have := ne_one hz
      field_simp
      ring
    rw [toUpper, Complex.exp_log hq, he, div_div_div_cancel_right₀ (ne_one hz), div_one]

private lemma exp_im (hw : w ∈ strip) : 0 < (Complex.exp w).im := by
  rw [Complex.exp_im]
  exact mul_pos (exp_pos _) (sin_pos_of_mem_Ioo hw)

private lemma toUpper_pos (hw : w ∈ strip) : 0 < (toUpper w).im := by
  have hp : 0 < (1 + Complex.exp w).im := by simpa using exp_im hw
  rw [toUpper, Complex.div_im, ← sub_div, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  exact div_pos (by linarith [exp_im hw]) (Complex.normSq_pos.mpr (ne_zero hp))

private lemma toUpper_deriv (hw : w ∈ strip) :
    HasDerivAt toUpper (toUpper w * (1 - toUpper w)) w := by
  have hn : 1 + Complex.exp w ≠ 0 := ne_zero (by simpa using exp_im hw)
  have h := Complex.hasDerivAt_exp w
  convert! h.div (h.const_add 1) hn using 1
  unfold toUpper
  field_simp

private def rot (a b : ℝ) := Complex.exp (((π * (b - a) / 2 : ℝ) : ℂ) * I)

private lemma projected (h : Angles a b c) (hz : 0 < z.im) :
    0 < (rot a b * (velocity a b c z * (z * (1 - z)))).re := by
  have hv : velocity a b c z * (z * (1 - z)) = Complex.exp
      (logF a b c z + (Complex.log z + Complex.log (1 - z))) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (ne_zero hz),
      Complex.exp_log (ne_one hz), velocity]
  rw [hv, rot, ← Complex.exp_add, Complex.exp_re]
  apply mul_pos (exp_pos _)
  apply cos_pos_of_mem_Ioo
  have ha := mul_le_mul_of_nonneg_left (Complex.arg_le_pi z) h.ha.le
  have hb := mul_le_mul_of_nonneg_left (Complex.neg_pi_lt_arg (1 - z)).le h.hb.le
  have hp := mul_nonneg h.ha.le (Complex.arg_nonneg_iff.mpr hz.le)
  have hn := mul_nonpos_of_nonneg_of_nonpos h.hb.le
    ((Complex.arg_neg_iff (z := 1 - z)).mpr (by simpa using hz)).le
  have hsum : a * π + b * π < π := by
    nlinarith [h.sum, mul_pos h.hc pi_pos]
  simp only [logF, Complex.add_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.log_im]
  constructor <;> linarith

private lemma strip_inj (h : Angles a b c) (hz : z ∈ strip) (hw : w ∈ strip)
    (he : primitive a b c (toUpper z) = primitive a b c (toUpper w)) : z = w := by
  by_contra hne
  let p (t : ℂ) := z + t * (w - z)
  let F (t : ℂ) := rot a b * primitive a b c (toUpper (p t)) / (w - z)
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ d : ℝ, HasDerivAt (fun u : ℝ => (F u).re) d t ∧ 0 < d := by
    have hmem : p t ∈ strip := by
      have h' := convex_Ioo (0 : ℝ) π hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [p, strip, mem_ofPred, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
      simp only [smul_eq_mul] at h'
      convert! h' using 1
      ring
    have hp : HasDerivAt p (w - z) (t : ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (t : ℂ)).mul_const (w - z)).const_add z)
    have hd := (((primitive_deriv h (toUpper_pos hmem)).comp _
      (toUpper_deriv hmem)).comp _ hp).const_mul (rot a b)
    refine ⟨_, (hd.div_const (w - z)).real_of_complex, ?_⟩
    simp only [← mul_assoc]
    rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hne))]
    simpa only [← mul_assoc] using projected h (toUpper_pos hmem)
  have hm : StrictMonoOn (fun u : ℝ => (F u).re) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨_, hd, _⟩ := hder t ht
      exact hd.continuousAt.continuousWithinAt
    · obtain ⟨_, hd, hd'⟩ := hder t (interior_subset ht)
      rwa [hd.deriv]
  have hl := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [F, p, he] at hl

theorem primitive_inj (h : Angles a b c) : InjOn (primitive a b c) {z : ℂ | 0 < z.im} := by
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := from_upper hx
  obtain ⟨w, hw, rfl⟩ := from_upper hy
  exact fun he => congrArg toUpper (strip_inj h hz hw he)

end TriangleTrace.SC
