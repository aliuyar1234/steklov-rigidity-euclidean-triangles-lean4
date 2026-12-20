module

public import TriangleTrace.Weak
public import TriangleTrace.SCInverse
public import TriangleTrace.Comparison

/-! Test the Euclidean weak problem by powers of the inverse map composed
with inward homotheties. Only the *tests* are differentiated at the boundary.
In particular, there is no pointwise regularity hypothesis on eigenfunctions. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open Complex (I)
open scoped Topology

namespace TriangleTrace

def Angles.turn {a b c : ℝ} (h : Angles a b c) (s : ℝ) := omega a b c (h.point s)

namespace Triangle

variable (T : Triangle) {t : ℝ} {z : ℂ}

lemma normal_norm (s : ℝ) : ‖T.normal s‖ = 1 := by
  rw [normal, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg T.pos.le, div_eq_iff T.pos.ne', one_mul, tangent, T.vA_dir, T.vB_dir]
  split_ifs <;> simp [T.vC_norm, SC.ray_norm]

lemma normal_meas : Measurable T.normal := by
  have ht : Measurable T.tangent := Measurable.piecewise measurableSet_Iio measurable_const
    (Measurable.piecewise measurableSet_Iio measurable_const measurable_const)
  unfold normal; fun_prop

lemma path_cont : ContinuousOn T.path (Ioo 0 1) := by
  refine ContinuousOn.congr (f := fun s => T.chart (T.angles.point s)) ?_ ?_
  · exact fun s hs => (T.chart_cont.continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.comp (T.angles.point_cont hs))).continuousWithinAt
  · intro s hs
    simpa only [T.angles.pos_point hs] using T.path_chart (T.angles.point s)

private lemma regular : ∀ᵐ s ∂ds, ∃ x : ℝ, x ≠ 0 ∧ x ≠ 1 ∧ position T.a T.b T.c x = s := by
  filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo,
    ds.ae_ne T.mB, ds.ae_ne (1 - T.mA)] with s hs h₁ h₂
  have he := T.angles.pos_point hs
  refine ⟨T.angles.point s, fun h => h₁ ?_, fun h => h₂ ?_, he⟩
  · rwa [h, T.cut₀, eq_comm] at he
  · rwa [h, T.cut₁, eq_comm] at he

def shrink (t : ℝ) (z : ℂ) := (t : ℂ) * T.chart I + ((1 - t : ℝ) : ℂ) * z

lemma inside (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ T.hull) : T.shrink t z ∈ T.domain := by
  have hh := T.hull_convex.combo_interior_self_mem_interior (T.chart_mem (z := I) (by simp [upper]))
    hz ht.1 (sub_nonneg.mpr ht.2.le) (add_sub_cancel ..)
  simpa only [Complex.real_smul, shrink, domain] using hh

lemma shrink_limit (z : ℂ) : Tendsto (fun t => T.shrink t z) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous (fun t => T.shrink t z) := by unfold shrink; fun_prop
  simpa [shrink] using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

private lemma small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

private lemma inner_limit (x : ℝ) : ∀ᶠ t in 𝓝[>] 0, T.shrink t (T.chart x) ∈ T.domain := by
  have hh := (T.path_boundary (Ioo_subset_Icc_self (T.angles.pos_mem x))).1
  rw [T.path_chart] at hh
  exact small.mono fun _ ht => T.inside ht hh

lemma turn_bound : ∀ᵐ s ∂ds, T.angles.turn s ≤ T.L * T.bound := by
  filter_upwards [T.regular] with s hs
  obtain ⟨x, hx, hx', rfl⟩ := hs
  have hn := (T.normal_limit hx hx' (T.shrink_limit _) (T.inner_limit x)).norm
  rw [norm_div, norm_mul, cayley_norm, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg T.pos.le, Real.norm_of_nonneg (omega_pos ..).le] at hn
  rw [Angles.turn, T.angles.point_pos, mul_comm, ← div_le_iff₀ T.pos]
  apply le_of_tendsto hn
  filter_upwards [T.inner_limit x] with t ht
  rw [norm_mul, T.normal_norm, mul_one]
  exact T.deriv_bound _ ht

private def test (n : ℕ) (t : ℝ) (z : ℂ) := T.G (T.shrink t z) ^ (n + 1)

private lemma test_analytic (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) (z : ℂ) (hz : z ∈ T.hull) :
    AnalyticAt ℂ (T.test n t) z := by
  have hg : AnalyticAt ℂ T.G (T.shrink t z) :=
    (show DifferentiableOn ℂ T.G T.domain from fun w hw =>
      (T.G_diff w hw).differentiableWithinAt).analyticAt (isOpen_interior.mem_nhds (T.inside ht hz))
  have hh : AnalyticAt ℂ (T.shrink t) z := by unfold shrink; fun_prop
  exact (hg.comp hh).fun_pow _

private lemma test_deriv (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ T.hull) :
    deriv (T.test n t) z = ((n : ℂ) + 1) * T.G (T.shrink t z) ^ n *
      (deriv T.G (T.shrink t z) * ↑(1 - t : ℝ)) := by
  have h : HasDerivAt (T.shrink t) ((1 - t : ℝ) : ℂ) z := by
    unfold shrink
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul ((1 - t : ℝ) : ℂ)).const_add
      ((t : ℂ) * T.chart I))
  unfold test
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
    ((((T.G_diff _ (T.inside ht hz)).hasDerivAt.comp z h).fun_pow (n + 1)).deriv)

private lemma normal_test_limit (n : ℕ) : ∀ᵐ s ∂ds,
    Tendsto (fun t => deriv (T.test n t) (T.path s) * T.normal s) (𝓝[>] 0)
      (𝓝 ((((n : ℂ) + 1) / T.L) * (T.angles.turn s * T.angles.circlePoint s ^ (n + 1)))) := by
  filter_upwards [T.regular] with s hs
  obtain ⟨x, hx, hx', rfl⟩ := hs
  have hb := (T.path_boundary (Ioo_subset_Icc_self (T.angles.pos_mem x))).1
  rw [T.path_chart] at hb ⊢
  rw [Angles.circlePoint, Angles.turn, T.angles.point_pos]
  have hg := T.G_limit (T.shrink_limit _) (T.inner_limit x)
  have hd := T.normal_limit hx hx' (T.shrink_limit _) (T.inner_limit x)
  have ht : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ)) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hl := (((hg.pow n).const_mul ((n : ℂ) + 1)).mul hd).mul ht
  convert! hl.congr' (f₂ := fun t => deriv (T.test n t) (T.chart x) *
    T.normal (position T.a T.b T.c x)) ?_ using 2
  · rw [pow_succ]; ring
  · filter_upwards [small] with t ht
    simp only [T.test_deriv n ht hb]
    ring

private lemma normal_test_bound (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ᵐ s ∂ds,
    ‖deriv (T.test n t) (T.path s) * T.normal s‖ ≤ ((n : ℝ) + 1) * T.bound := by
  filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with s hs
  have hh := (T.path_boundary (Ioo_subset_Icc_self hs)).1
  have hm := T.inside ht hh
  rw [norm_mul, T.normal_norm, mul_one, T.test_deriv n ht hh, norm_mul, norm_mul, norm_pow,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
    (T.G_bound hm))) ((mul_le_of_le_one_right (norm_nonneg _) (by linarith [ht.1])).trans
      (T.deriv_bound _ hm)) (by have := ht.2; exact mul_nonneg (norm_nonneg _) (by linarith))
    (by positivity)

private lemma paired (e : BoundarySpace) {U : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {C : ℝ}
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable (U t) ds)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᵐ s ∂ds, ‖U t s‖ ≤ C)
    (hl : ∀ᵐ s ∂ds, Tendsto (fun t => U t s) (𝓝[>] 0) (𝓝 (f s))) :
    Tendsto (fun t => ∫ s, (e s : ℂ) * U t s ∂ds) (𝓝[>] 0)
      (𝓝 (∫ s, (e s : ℂ) * f s ∂ds)) := by
  have := ds_probability
  have he := (Lp.memLp e).integrable (by norm_num)
  exact tendsto_integral_filter_of_dominated_convergence (fun s => ‖e s‖ * C)
    (small.mono fun t ht => (Complex.continuous_ofReal.comp_aestronglyMeasurable
      he.aestronglyMeasurable).mul (hm t ht))
    (small.mono fun t ht => (hb t ht).mono fun s hs => by
      rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    (he.norm.mul_const _) (hl.mono fun s hs => hs.const_mul _)

variable {T} {σ : ℝ} {e : BoundarySpace}

private lemma meas {f : ℂ → ℂ} (hf : ∀ z ∈ T.hull, AnalyticAt ℂ f z) :
    AEStronglyMeasurable (fun s => f (T.path s)) ds := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  intro s hs
  exact (hf _ (T.path_boundary (Ioo_subset_Icc_self hs)).1).continuousAt.comp_continuousWithinAt
    (T.path_cont s hs)

private lemma test_limit (T : Triangle) (e : BoundarySpace) (n : ℕ) :
    Tendsto (fun t => ∫ s, (e s : ℂ) * T.test n t (T.path s) ∂ds) (𝓝[>] 0)
      (𝓝 (∫ s, (e s : ℂ) * T.angles.circlePoint s ^ (n + 1) ∂ds)) :=
  paired e (U := fun t s => T.test n t (T.path s)) (C := 1)
    (f := fun s => T.angles.circlePoint s ^ (n + 1))
    (fun t ht => meas (T.test_analytic n ht)) (by
      intro t ht
      filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with s hs
      rw [test, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (T.G_bound (T.inside ht
        (T.path_boundary (Ioo_subset_Icc_self hs)).1))) (by
      filter_upwards [T.regular] with s hs
      obtain ⟨x, -, -, rfl⟩ := hs
      rw [T.path_chart, Angles.circlePoint, T.angles.point_pos]
      exact (T.G_limit (T.shrink_limit _) (T.inner_limit x)).pow _)

lemma powers_of_annihilate
    (h : ∀ f : ℂ → ℂ, (∀ z ∈ T.hull, AnalyticAt ℂ f z) → (∫ s, (e s : ℂ) * f (T.path s) ∂ds) = 0)
    (n : ℕ) : (∫ s, (e s : ℂ) * T.angles.circlePoint s ^ n ∂ds) = 0 := by
  cases n with
  | zero => simpa using h (fun _ => 1) (by intros; fun_prop)
  | succ n => exact tendsto_nhds_unique ((T.test_limit e n).congr'
      (small.mono fun t ht => h _ (T.test_analytic n ht))) tendsto_const_nhds

theorem WeakMode.moment (he : T.WeakMode σ e) (n : ℕ) :
    ((n : ℂ) + 1) * (∫ s, (e s : ℂ) * (T.angles.turn s * T.angles.circlePoint s ^ (n + 1)) ∂ds) =
    T.L * (σ : ℂ) * ∫ s, (e s : ℂ) * T.angles.circlePoint s ^ (n + 1) ∂ds := by
  have hl := paired e (U := fun t s => deriv (T.test n t) (T.path s) * T.normal s)
    (fun t ht => (meas (fun z hz => (T.test_analytic n ht z hz).deriv)).mul
      T.normal_meas.aestronglyMeasurable) (fun _ => T.normal_test_bound n) (T.normal_test_limit n)
  have hr := T.test_limit e n
  have hh := tendsto_nhds_unique (hl.congr' (small.mono fun t ht => he.green
    (T.test_analytic n ht))) (hr.const_mul (σ : ℂ))
  simp only [mul_left_comm _ (((n : ℂ) + 1) / T.L), integral_const_mul] at hh
  rw [div_mul_eq_mul_div, div_eq_iff (Complex.ofReal_ne_zero.mpr T.pos.ne')] at hh
  rw [hh]; ring

end Triangle
end TriangleTrace
