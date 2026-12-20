module

public import TriangleTrace.SCStrip
public import TriangleTrace.Plane

/-! Boundary correspondence. The Euclidean parametrization starts at r, runs
to p, then q and back to r, at constant speed equal to the perimeter. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Real EuclideanGeometry
open scoped ComplexConjugate Topology

namespace TriangleTrace

namespace SC

variable {a b c x : ℝ}

lemma cut₀ (h : Angles a b c) : position a b c 0 = side b a c := by
  rw [position, restrict_congr_set Iio_ae_eq_Iic.symm, left_mass h]

lemma cut₁ (h : Angles a b c) : 1 - position a b c 1 = side a b c := by
  rw [position, ← weight_integral h, ← setIntegral_compl measurableSet_Iic (weight_int h),
    compl_Iic, weight_integral h, right_mass h]

lemma incoming (a b c : ℝ) (hx : x ≤ 0) :
    primitive a b c x = position a b c x * ray a := by
  rw [primitive, Complex.ofReal_re, Complex.ofReal_im, position, ← integral_complex_ofReal,
    ← integral_mul_const, restrict_congr_set Iio_ae_eq_Iic.symm]
  apply setIntegral_congr_fun measurableSet_Iio
  intro t ht
  rw [profile_zero, direction, ite_eq_left (lt_of_lt_of_le ht hx)]

lemma middle (h : Angles a b c) (hx : x ∈ Icc (0 : ℝ) 1) :
    primitive a b c x - primitive a b c 0 = ↑(position a b c x - position a b c 0) := by
  rw [primitive, primitive, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    intervalIntegral.integral_Iic_sub_Iic (profile_int h 0).integrableOn
      (profile_int h 0).integrableOn, h.pos_diff, intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_of_le hx.1, ← integral_complex_ofReal,
    restrict_congr_set Ioo_ae_eq_Ioc.symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  rw [profile_zero, direction, ite_eq_right ht.1.not_gt, ite_eq_left (ht.2.trans_le hx.2), mul_one]

lemma outgoing (h : Angles a b c) (hx : 1 ≤ x) :
    -primitive a b c x = ↑(1 - position a b c x) * conj (ray b) := by
  rw [primitive, Complex.ofReal_re, Complex.ofReal_im, position, ← zero_sub,
    ← profile_total h 0, ← weight_integral h,
    ← setIntegral_compl measurableSet_Iic (profile_int h 0),
    ← setIntegral_compl measurableSet_Iic (weight_int h), compl_Iic,
    ← integral_complex_ofReal, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 1 < t := hx.trans_lt ht
  rw [profile_zero, direction, ite_eq_right (zero_lt_one.trans ht').not_gt, ite_eq_right ht'.not_gt]

end SC

def det (p q r : Plane) : ℝ := ((r - p) * conj (q - p)).im

private lemma polar (p q r : Plane) (h : ¬Collinear ℝ {p, q, r}) (hc : 0 ≤ det p q r) :
    (r - p) * conj (q - p) = -(ray (fraction p q r)) * ↑(dist p r * dist p q) := by
  let z := (r - p) * conj (q - p)
  let θ := π * fraction p q r
  let d := dist p r * dist p q
  have hn : ‖z‖ = d := by
    rw [show ‖z‖ = _ from norm_mul _ _, Complex.norm_conj, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm r p, dist_comm q p]
  have he : z.re = cos θ * d := by
    unfold θ d fraction
    rw [mul_div_cancel₀ _ pi_ne_zero, angle_comm, EuclideanGeometry.angle, vsub_eq_sub,
      vsub_eq_sub, dist_comm p r, dist_comm p q, dist_eq_norm, dist_eq_norm, mul_comm ‖r - p‖,
      InnerProductGeometry.cos_angle_mul_norm_mul_norm, Complex.inner]
  have hs : z.im = sin θ * d := by
    have hpos : 0 ≤ sin θ := (sin_angle_pos (plane_angles h).first).le
    change 0 ≤ z.im at hc
    apply (sq_eq_sq₀ hc (mul_nonneg hpos (mul_nonneg dist_nonneg dist_nonneg))).mp
    have hn' := Complex.sq_norm z
    rw [hn, Complex.normSq_apply, he] at hn'
    linear_combination -hn' - d ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [ray, neg_neg]
  apply Complex.ext
  · rw [Complex.mul_re _ (↑d), Complex.add_re, Complex.mul_I_re, Complex.ofReal_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re, neg_zero, add_zero, mul_zero, sub_zero]
    exact he
  · rw [Complex.mul_im _ (↑d), Complex.add_im, Complex.mul_I_im, Complex.ofReal_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re, zero_add, mul_zero, zero_add]
    exact hs

structure Triangle where
  p : Plane
  q : Plane
  r : Plane
  nondeg : ¬Collinear ℝ {p, q, r}
  ccw : 0 ≤ det p q r

theorem orient (p q r : Plane) (h : ¬Collinear ℝ {p, q, r}) :
    ∃ T : Triangle, ({T.p, T.q, T.r} : Set Plane) = {p, q, r} := by
  rcases le_total 0 (det p q r) with hd | hd
  · exact ⟨⟨p, q, r, h, hd⟩, rfl⟩
  have he : det p r q = -det p q r := by
    simp only [det, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  exact ⟨⟨p, r, q, by rwa [pair_comm], he.symm ▸ neg_nonneg.mpr hd⟩, by dsimp; rw [pair_comm]⟩

namespace Triangle

variable (T : Triangle)

def hull := convexHull ℝ {T.p, T.q, T.r}
def domain := interior T.hull
def L := perimeter T.p T.q T.r
def mA := dist T.q T.r / T.L
def mB := dist T.r T.p / T.L
def mC := dist T.p T.q / T.L
def vA := (T.r - T.q) / (T.mA : ℂ)
def vB := (T.p - T.r) / (T.mB : ℂ)
def vC := (T.q - T.p) / (T.mC : ℂ)

def path (s : ℝ) : Plane :=
  if s < T.mB then T.r + s • T.vB else if s < 1 - T.mA then T.p + (s - T.mB) • T.vC
  else T.r - (1 - s) • T.vA

def tangent (s : ℝ) : Plane := if s < T.mB then T.vB else if s < 1 - T.mA then T.vC else T.vA
def normal (s : ℝ) := -Complex.I * T.tangent s / (T.L : ℂ)

lemma pos : 0 < T.L := add_pos_of_nonneg_of_pos (add_nonneg dist_nonneg dist_nonneg)
  (dist_pos.mpr (ne₁₃_of_not_collinear T.nondeg).symm)

lemma mA_pos : 0 < T.mA := div_pos (dist_pos.mpr (ne₂₃_of_not_collinear T.nondeg)) T.pos
lemma mB_pos : 0 < T.mB := div_pos (dist_pos.mpr (ne₁₃_of_not_collinear T.nondeg).symm) T.pos
lemma mC_pos : 0 < T.mC := div_pos (dist_pos.mpr (ne₁₂_of_not_collinear T.nondeg)) T.pos

lemma full : 1 - T.mA - T.mB = T.mC := by
  have := T.pos
  unfold mA mB mC
  field_simp
  unfold L perimeter
  ring

lemma vC_norm : ‖T.vC‖ = T.L := by
  rw [vC, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos T.mC_pos, ← dist_eq_norm,
    dist_comm, div_eq_iff T.mC_pos.ne', mC, mul_div_cancel₀ _ T.pos.ne']

lemma vC_ne : T.vC ≠ 0 := norm_pos_iff.mp (T.vC_norm.symm ▸ T.pos)

abbrev a := fraction T.p T.q T.r
abbrev b := fraction T.q T.r T.p
abbrev c := fraction T.r T.p T.q
lemma angles : Angles T.a T.b T.c := plane_angles T.nondeg

lemma vB_dir : T.vB = T.vC * ray T.a := by
  have hp := polar T.p T.q T.r T.nondeg T.ccw
  rw [dist_comm T.p T.r, Complex.ofReal_mul] at hp
  have he := congrArg (fun z : ℂ => z * (T.q - T.p)) hp
  rw [mul_assoc, Complex.conj_mul', ← dist_eq_norm, dist_comm T.q T.p] at he
  have hh : (dist T.p T.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (dist_pos.mpr (ne₁₂_of_not_collinear T.nondeg)).ne'
  have hL := Complex.ofReal_ne_zero.mpr T.pos.ne'
  rw [vB, vC, div_mul_eq_mul_div, div_eq_div_iff (Complex.ofReal_ne_zero.mpr T.mB_pos.ne')
    (Complex.ofReal_ne_zero.mpr T.mC_pos.ne'), mC, mB, Complex.ofReal_div, Complex.ofReal_div]
  field_simp
  apply mul_right_cancel₀ hh
  unfold a
  linear_combination -he

lemma cut₀ : position T.a T.b T.c 0 = T.mB := by
  rw [SC.cut₀ T.angles, side_flip, mB, eq_div_iff T.pos.ne', mul_comm]
  have h : ¬Collinear ℝ {T.q, T.r, T.p} := by rw [pair_comm, insert_comm]; exact T.nondeg
  rw [show T.L = perimeter T.q T.r T.p by unfold L perimeter; ring]
  exact opposite_length h

lemma cut₁ : position T.a T.b T.c 1 = 1 - T.mA := by
  have h : side T.a T.b T.c = T.mA := by
    rw [mA, eq_div_iff T.pos.ne', mul_comm]; exact opposite_length T.nondeg
  linarith [SC.cut₁ T.angles]

def chart (z : ℂ) := T.r + T.vC * SC.primitive T.a T.b T.c z

lemma chart_zero : T.chart 0 = T.p := by
  have he := SC.incoming T.a T.b T.c (le_refl (0 : ℝ))
  rw [Complex.ofReal_zero, T.cut₀] at he
  rw [chart, he, mul_left_comm T.vC, ← T.vB_dir, vB,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr T.mB_pos.ne'), add_sub_cancel]

lemma mid_chart {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    T.chart x = T.p + (position T.a T.b T.c x - T.mB) • T.vC := by
  have he := SC.middle T.angles hx
  rw [T.cut₀] at he
  rw [← T.chart_zero, chart, chart, Complex.real_smul, ← he]
  ring

lemma chart_one : T.chart 1 = T.q := by
  have he := T.mid_chart (right_mem_Icc.mpr zero_le_one)
  rw [Complex.ofReal_one, T.cut₁, T.full, Complex.real_smul, vC,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr T.mC_pos.ne'), add_sub_cancel] at he
  exact he

lemma vA_dir : T.vA = T.vC * conj (ray T.b) := by
  have he := SC.outgoing T.angles (le_refl (1 : ℝ))
  rw [Complex.ofReal_one, T.cut₁, sub_sub_cancel] at he
  rw [vA, div_eq_iff (Complex.ofReal_ne_zero.mpr T.mA_pos.ne'), ← T.chart_one, chart]
  linear_combination T.vC * he

lemma path_chart (x : ℝ) : T.path (position T.a T.b T.c x) = T.chart x := by
  unfold path
  simp only [← T.cut₀, ← T.cut₁, T.angles.pos_mono.lt_iff_lt]
  split_ifs with hl hm
  · rw [chart, SC.incoming T.a T.b T.c hl.le, Complex.real_smul, T.vB_dir, mul_left_comm]
  · rw [T.cut₀, T.mid_chart ⟨le_of_not_gt hl, hm.le⟩]
  · rw [chart, Complex.real_smul, T.vA_dir, mul_left_comm, ← SC.outgoing T.angles (le_of_not_gt hm),
      mul_neg, sub_neg_eq_add]

lemma speed_chart (x : ℝ) :
    T.tangent (position T.a T.b T.c x) = T.vC * direction T.a T.b x := by
  simp only [tangent, ← T.cut₀, ← T.cut₁, T.angles.pos_mono.lt_iff_lt,
    direction, T.vA_dir, T.vB_dir]
  split_ifs <;> simp

end Triangle
end TriangleTrace
