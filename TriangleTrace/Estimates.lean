module

public import TriangleTrace.Lift

/-! Apply the divergence theorem to the square times the vector field
pointing away from the centroid. Its outward component is strictly positive
on every side. This proves both trace continuity and the reverse bound. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Complex (I)
open scoped ComplexConjugate RealInnerProductSpace

namespace TriangleTrace.Triangle

variable (T : Triangle)

private def radial (z : ℂ) := 3 * conj z - conj (T.p + T.q + T.r)

private lemma radial_diff (z : ℂ) : ContDiffAt ℝ 1 T.radial z :=
  (contDiffAt_const.mul Complex.conjCLE.contDiff.contDiffAt).sub contDiffAt_const

private lemma radial_div (z : ℂ) : dx T.radial z + I * dy T.radial z = 6 := by
  have h : HasFDerivAt T.radial _ z :=
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.const_mul (3:ℂ)).sub_const _)
  rw [dx, dy, h.fderiv]
  simp [mul_left_comm I]
  ring

private lemma radial_edge {p q r a : ℂ} {m t : ℝ} (hm : (m:ℂ) * a = q-p) :
    m * ((3 * conj (p + t*a) - conj (p+q+r)) * (-I*a)).re = det p q r := by
  rw [show q = p + m*a by rw [hm]; ring]
  simp only [det, map_add, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma outward : ∀ᵐ s ∂ds, det T.p T.q T.r ≤ T.L * (T.radial (T.path s) * T.normal s).re := by
  have h (i : Ray) (hi : forward i = true) : ∀ᵐ s ∂volume.restrict (T.arc i),
      det T.p T.q T.r ≤ T.L * (T.radial (T.path s) * T.normal s).re := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (T.arc i) from measurableSet_Ioo)] with s hs
    rw [normal, ← mul_div_assoc, Complex.div_ofReal_re, mul_div_cancel₀ _ T.pos.ne',
      (T.arc_path i hs).1, (T.arc_path i hs).2, sense, ite_eq_left hi, one_mul]
    apply le_of_mul_le_mul_left _ (T.len_pos i)
    refine (mul_le_of_le_one_left T.det_pos.le (T.len_le i)).trans (le_of_eq ?_)
    have hv : (T.len i:ℂ) * T.velocityAt i = T.vertexAt (back i) - T.vertexAt i := by
      rw [T.vertex_back, add_sub_cancel_left]
    have hr (p q r : ℂ) : det p q r = det q r p := by
      simp [det, Complex.mul_im]; ring
    unfold radial
    symm
    fin_cases i <;> simp [forward] at hi
    · exact radial_edge hv
    · rw [show T.p + T.q + T.r = T.q + T.r + T.p by ring, hr T.p T.q T.r]
      exact radial_edge hv
    · rw [show T.p + T.q + T.r = T.r + T.p + T.q by ring, hr T.p T.q T.r, hr T.q T.r T.p]
      exact radial_edge hv
  rw [T.arc_decomposition 0, ae_add_measure_iff, ae_add_measure_iff]
  exact ⟨⟨h 0 rfl, h 4 rfl⟩,h 2 rfl⟩

lemma l2_sq {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {x : Lp E 2 μ} {g : α → E} (hx : ⇑x =ᵐ[μ] g) :
    ‖x‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx] with z hz using by rw [hz, real_inner_self_eq_norm_sq]

lemma l2_sq_real {α : Type} [MeasurableSpace α]
    {μ : Measure α} {x : Lp ℝ 2 μ} {g : α → ℝ} (hx : ⇑x =ᵐ[μ] g) :
    ‖x‖ ^ 2 = ∫ z, (g z) ^ 2 ∂μ := by simp [l2_sq hx, Real.norm_eq_abs]

private lemma point_bounds (u : ℝ) (g b : ℂ) {C δ : ℝ} (hb : ‖b‖ ≤ C) (hd : 0 < δ) :
    5*u^2 - C^2*‖g‖^2 ≤ (2*(u:ℂ)*g*b + ↑(u*u)*(6:ℂ)).re ∧
    (2*(u:ℂ)*g*b + ↑(u*u)*(6:ℂ)).re ≤ (6+C^2/δ)*u^2 + δ*‖g‖^2 := by
  have h := Complex.abs_re_le_norm (2*(u:ℂ)*g*b)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat] at h
  have he := abs_le.mp (h.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
  have h' : (2*(u:ℂ)*g*b + ↑(u*u)*(6:ℂ)).re = (2*(u:ℂ)*g*b).re + 6*u^2 := by
    rw [Complex.add_re]; congr 1; norm_num [Complex.mul_re]; ring
  rw [h']
  constructor
  · nlinarith only [he.1, sq_nonneg (|u| - C*‖g‖), sq_abs u]
  refine (add_le_add_left he.2 _).trans ?_
  field_simp
  nlinarith only [sq_nonneg (C*|u| - δ*‖g‖), congrArg (C^2 * ·) (sq_abs u)]

private lemma smooth_estimates {w : T.Fields} (hw : w ∈ T.smooth) {C δ : ℝ}
    (hC : ∀ z ∈ T.hull, ‖T.radial z‖ ≤ C) (hd : 0 < δ) :
    det T.p T.q T.r * ‖w.2.2‖^2 ≤ (6+C^2/δ)*‖w.1‖^2 + δ*‖w.2.1‖^2 ∧
    5*‖w.1‖^2 - C^2*‖w.2.1‖^2 ≤ T.L*C*‖w.2.2‖^2 := by
  obtain ⟨u,hu,hx,hg,he⟩ := hw
  have hv : T.Regular (u*u) := fun z hz => (hu z hz).mul (hu z hz)
  have hh := hv.green (fun z _ => T.radial_diff z)
  simp only [T.radial_div] at hh
  let A (z : ℂ) := grad (u*u) z * T.radial z + ↑((u*u) z)*(6:ℂ)
  let B (s : ℝ) := (T.L:ℂ) * ((↑((u*u) (T.path s)):ℂ) * (T.radial (T.path s) * T.normal s))
  have hc : ContinuousOn T.radial T.hull := fun z _ => (T.radial_diff z).continuousAt.continuousWithinAt
  have ha : Integrable A T.area := (T.area_L2 (f := A) ((hv.grad_cont.mul hc).add
    ((Complex.continuous_ofReal.comp_continuousOn hv.cont).mul continuousOn_const))).integrable
      (by norm_num)
  have hb : Integrable B ds := (((T.boundary_L2 hv.cont).ofReal.integrable_mul
    (T.with_normal hc)).const_mul _)
  have eq : (∫ z, (A z).re ∂T.area) = ∫ s, (B s).re ∂ds := by
    have h : (∫ z, A z ∂T.area) = ∫ s, B s ∂ds := hh.trans (integral_const_mul _ _).symm
    exact (integral_re ha).trans ((congrArg Complex.re h).trans (integral_re hb).symm)
  have hA (z : ℂ) (hz : z ∈ T.hull) :
      5*(u z)^2 - C^2*‖grad u z‖^2 ≤ (A z).re ∧
      (A z).re ≤ (6+C^2/δ)*(u z)^2 + δ*‖grad u z‖^2 := by
    have hj := (hu z hz).differentiableAt one_ne_zero
    have e : grad (u*u) z = 2 * (u z:ℂ) * grad u z := by
      unfold grad; rw [fderiv_mul hj hj]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    unfold A; rw [e]
    exact point_bounds _ _ _ (hC z hz) hd
  have hB (s : ℝ) : (B s).re = T.L * (T.radial (T.path s) * T.normal s).re * u (T.path s)^2 := by
    simp only [B, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Pi.mul_apply]
    ring
  have hu' := (memLp_two_iff_integrable_sq (T.area_L2 hu.cont).aestronglyMeasurable).mp (T.area_L2 hu.cont)
  have hg' := (memLp_two_iff_integrable_sq_norm (T.area_L2 hu.grad_cont).aestronglyMeasurable).mp
    (T.area_L2 hu.grad_cont)
  have he' := (memLp_two_iff_integrable_sq (T.boundary_L2 hu.cont).aestronglyMeasurable).mp
    (T.boundary_L2 hu.cont)
  rw [l2_sq_real he, l2_sq_real hx, l2_sq hg]
  constructor
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hu'.const_mul _) (hg'.const_mul _)]
    refine le_trans (b := ∫ s, (B s).re ∂ds) (integral_mono_ae (he'.const_mul _) hb.re ?_) ?_
    · filter_upwards [T.outward] with s hs
      rw [hB]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    rw [← eq]
    exact integral_mono_ae ha.re ((hu'.const_mul _).add (hg'.const_mul _))
      (T.area_mem.mono fun z hz => (hA z hz).2)
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hu'.const_mul _) (hg'.const_mul _)]
    refine le_trans (b := ∫ z, (A z).re ∂T.area)
      (integral_mono_ae ((hu'.const_mul _).sub (hg'.const_mul _)) ha.re
        (T.area_mem.mono fun z hz => (hA z hz).1)) ?_
    rw [eq]
    apply integral_mono_ae hb.re (he'.const_mul _)
    filter_upwards [T.path_mem] with s hs
    rw [RCLike.re_to_complex, hB]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ T.pos.le) (sq_nonneg _)
    exact (Complex.re_le_norm _).trans (by rw [norm_mul,T.normal_norm,mul_one]; exact hC _ hs)

theorem estimates : ∃ C : ℝ, 0 < C ∧ ∀ (w : T.H1) (δ : ℝ), 0 < δ →
    det T.p T.q T.r * ‖T.tr w‖^2 ≤ (6+C^2/δ)*‖w.val.1‖^2 + δ*‖T.gradient w‖^2 ∧
    5*‖w.val.1‖^2 - C^2*‖T.gradient w‖^2 ≤ T.L*C*‖T.tr w‖^2 := by
  obtain ⟨C,hC⟩ := T.hull_compact.exists_bound_of_continuousOn (f := T.radial)
    fun z _ => (T.radial_diff z).continuousAt.continuousWithinAt
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun w δ hd => ?_⟩
  let S := {x : T.Fields | det T.p T.q T.r * ‖x.2.2‖^2 ≤ (6+(max 1 C)^2/δ)*‖x.1‖^2 + δ*‖x.2.1‖^2 ∧
    5*‖x.1‖^2 - (max 1 C)^2*‖x.2.1‖^2 ≤ T.L*max 1 C*‖x.2.2‖^2}
  have hs : IsClosed S := by
    simp only [S, ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  exact closure_minimal (s := (T.smooth : Set T.Fields))
    (fun _ hx => T.smooth_estimates hx (fun z hz => le_max_of_le_right (hC z hz)) hd) hs w.property

end TriangleTrace.Triangle
