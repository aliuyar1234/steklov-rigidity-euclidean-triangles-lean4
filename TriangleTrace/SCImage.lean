module

public import TriangleTrace.SCSides
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The primitive maps the upper half-plane onto the open Euclidean triangle.
No Riemann mapping theorem is needed. The image is open; its compactification
adds only points on the sides. Linear separation and connectedness suffice. -/

@[expose] public section
noncomputable section
open Filter Set
open Complex (I)
open scoped ComplexConjugate Topology

namespace TriangleTrace.Triangle

private lemma rotate (p q r : Plane) : det q r p = det p q r := by
  simp only [det, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma boundary {p q r : Plane} (hc : 0 ≤ det p q r) (hne : p ≠ q)
    {z : Plane} (hz : z ∈ segment ℝ p q) :
    z ∈ convexHull ℝ {p, q, r} ∧ z ∉ interior (convexHull ℝ {p, q, r}) := by
  refine ⟨?_, fun hi => ?_⟩
  · rw [← convexHull_pair] at hz
    exact convexHull_mono (by simp [insert_subset_iff]) hz
  let f := Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (conj (q - p)))
  have he (x : Plane) : f x - f p = det p q x := by
    rw [← map_sub, det, mul_comm]; rfl
  have hq : f q = f p := by
    rw [← sub_eq_zero, he, det, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
  have he' : f z = f p := by
    rw [segment_eq_image] at hz
    obtain ⟨t, -, rfl⟩ := hz
    rw [map_add, map_smul, map_smul, hq, ← add_smul, sub_add_cancel, one_smul]
  have hh : convexHull ℝ {p, q, r} ⊆ {x | f p ≤ f x} := by
    refine convexHull_min ?_ (convex_halfSpace_ge ⟨map_add f, map_smul f⟩ _)
    simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, hq, le_refl, true_and]
    exact sub_nonneg.mp ((he r).symm ▸ hc)
  have hm : IsMinOn f (convexHull ℝ {p, q, r}) z := fun x hx => he'.trans_le (hh hx)
  have hf := (hm.isLocalMin (mem_interior_iff_mem_nhds.mp hi)).hasFDerivAt_eq_zero f.hasFDerivAt
  have hz' : f ((q - p) * I) = 0 := by rw [hf]; rfl
  change (conj (q - p) * ((q - p) * I)).im = 0 at hz'
  rw [← mul_assoc, Complex.conj_mul', Complex.mul_I_im, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hz'
  exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).ne' hz'

private lemma along (p q : Plane) {t d : ℝ} (hd : 0 < d) (ht : t ∈ Icc 0 d) :
    p + t • ((q - p) / (d : ℂ)) ∈ segment ℝ p q := by
  rw [segment_eq_image]
  refine ⟨t / d, ⟨div_nonneg ht.1 hd.le, (div_le_one hd).mpr ht.2⟩, ?_⟩
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
  ring

variable (T : Triangle) {z : ℂ}

lemma path_boundary {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.path s ∈ T.hull ∧ T.path s ∉ T.domain := by
  unfold domain hull path
  split_ifs with h₁ h₂
  · rw [show ({T.p, T.q, T.r} : Set Plane) = {T.r, T.p, T.q} by rw [insert_comm T.r, pair_comm]]
    exact boundary (by rw [rotate, rotate]; exact T.ccw) (ne₁₃_of_not_collinear T.nondeg).symm
      (along T.r T.p T.mB_pos ⟨hs.1, h₁.le⟩)
  · exact boundary T.ccw (ne₁₂_of_not_collinear T.nondeg) (along T.p T.q T.mC_pos
      ⟨sub_nonneg.mpr (not_lt.mp h₁), by linarith [T.full]⟩)
  · rw [insert_comm, pair_comm]
    apply boundary (r := T.p) (by rw [rotate]; exact T.ccw) (ne₂₃_of_not_collinear T.nondeg)
    rw [segment_symm, vA, sub_eq_add_neg, ← smul_neg, ← neg_div, neg_sub]
    exact along T.r T.q T.mA_pos ⟨sub_nonneg.mpr hs.2, by linarith⟩

lemma vertex : T.r ∈ T.hull ∧ T.r ∉ T.domain := by
  have h := T.path_boundary (left_mem_Icc.mpr zero_le_one)
  simpa only [path, ite_eq_left T.mB_pos, zero_smul, add_zero] using h

def upper := {z : ℂ | 0 < z.im}
lemma upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

lemma chart_cont : Continuous T.chart :=
  continuous_const.add (continuous_const.mul (SC.primitive_cont T.angles))

def speed (z : ℂ) := T.vC * SC.velocity T.a T.b T.c z

lemma speed_ne (z : ℂ) : T.speed z ≠ 0 := mul_ne_zero T.vC_ne (SC.velocity_ne _ _ _ _)

lemma chart_strict (hz : z ∈ upper) : HasStrictDerivAt T.chart (T.speed z) z := by
  have h (w) (hw : w ∈ upper) : HasDerivAt T.chart (T.speed w) w :=
    ((SC.primitive_deriv T.angles hw).const_mul T.vC).const_add _
  have hd : DifferentiableOn ℂ T.chart upper := fun w hw =>
    (h w hw).differentiableAt.differentiableWithinAt
  rw [← (h z hz).deriv]
  exact (hd.analyticAt (upper_open.mem_nhds hz)).hasStrictDerivAt

lemma chart_inj : InjOn T.chart upper := by
  intro x hx y hy he
  exact SC.primitive_inj T.angles hx hy (mul_left_cancel₀ T.vC_ne (add_left_cancel he))

lemma chart_open : IsOpen (T.chart '' upper) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [← (T.chart_strict hw).map_nhds_eq (T.speed_ne w)]
  exact image_mem_map (upper_open.mem_nhds hw)

private def K := insert T.r (range T.chart)

private lemma K_compact : IsCompact T.K := by
  have ht : Tendsto T.chart (cocompact ℂ) (𝓝 T.r) := by
    unfold chart
    simpa only [mul_zero, add_zero] using
      (((SC.primitive_infty T.angles).const_mul T.vC).const_add T.r)
  exact ht.isCompact_insert_range_of_cocompact T.chart_cont

private lemma sub_K : T.chart '' upper ⊆ T.K := fun _ hz => .inr (image_subset_range _ _ hz)

private lemma K_cases (hz : z ∈ T.K) :
    z ∈ T.chart '' upper ∨ (z ∈ T.hull ∧ z ∉ T.domain) := by
  rcases hz with he | ⟨w, rfl⟩
  · exact .inr (he.symm ▸ T.vertex)
  rcases lt_trichotomy 0 w.im with h | h | h
  · exact .inl ⟨w, h, rfl⟩
  · have hw : (w.re : ℂ) = w := Complex.ext rfl h
    have hb := T.path_boundary (Ioo_subset_Icc_self (T.angles.pos_mem w.re))
    rw [T.path_chart, hw] at hb
    exact .inr hb
  · left
    refine ⟨conj w, by simpa [upper] using h, ?_⟩
    simp only [chart, SC.primitive, Complex.conj_re, Complex.conj_im, SC.profile,
      neg_eq_zero, abs_neg]

lemma hull_convex : Convex ℝ T.hull := convex_convexHull ..

lemma hull_closed : IsClosed T.hull := Finite.isClosed_convexHull ℝ (by simp)

private lemma K_hull : T.K ⊆ T.hull := by
  intro w hw
  by_contra hn
  obtain ⟨f, u, hu, hw'⟩ := geometric_hahn_banach_closed_point T.hull_convex T.hull_closed hn
  obtain ⟨x, hx, hm⟩ := T.K_compact.exists_isMaxOn ⟨w, hw⟩ f.continuous.continuousOn
  rcases T.K_cases hx with ho | ⟨hf, -⟩
  · have hf := (hm.isLocalMax (mem_of_superset (T.chart_open.mem_nhds ho) T.sub_K)).hasFDerivAt_eq_zero
      f.hasFDerivAt
    have he := (hu T.r T.vertex.1).trans hw'
    rw [hf] at he
    exact lt_irrefl _ he
  · exact (hu x hf).not_ge (hw'.le.trans (hm hw))

theorem chart_image : T.chart '' upper = T.domain := by
  have hi : T.chart '' upper ⊆ T.domain := interior_maximal (T.sub_K.trans T.K_hull) T.chart_open
  refine Subset.antisymm hi (T.hull_convex.interior.isPreconnected.subset_of_closure_inter_subset
    T.chart_open ?_ ?_)
  · have hm : T.chart I ∈ T.chart '' upper := ⟨I, by simp [upper], rfl⟩
    exact ⟨_, hi hm, hm⟩
  · intro w hw
    exact (T.K_cases (closure_minimal T.sub_K T.K_compact.isClosed hw.1)).resolve_right
      (fun h => h.2 hw.2)

def inverse := Function.invFunOn T.chart upper

lemma inverse_chart (hz : z ∈ upper) : T.inverse (T.chart z) = z :=
  T.chart_inj.leftInvOn_invFunOn hz

lemma inverse_deriv (hz : z ∈ upper) :
    HasDerivAt T.inverse (T.speed z)⁻¹ (T.chart z) :=
  ((T.chart_strict hz).to_local_left_inverse (T.speed_ne z)
    ((eventually_mem_set.mpr (upper_open.mem_nhds hz)).mono fun _ => T.inverse_chart)).hasDerivAt

end TriangleTrace.Triangle
