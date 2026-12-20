module

public import TriangleTrace.Dual

/-! From Cartesian weak eigenfunctions to the operator used in the trace proof.
The positive first eigenvalue and Parseval give boundedness of the centered
trace on finite sums. Its extension is identified using the total dual family. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter ContinuousLinearMap
open scoped RealInnerProductSpace lp

namespace TriangleTrace.Triangle

private abbrev Coeff := (ℕ × ℂ) →₀ ℝ

private def B : Coeff →ₗ[ℝ] Harmonics :=
  Finsupp.linearCombination ℝ (fun i => lp.single 2 i.1 i.2)

private lemma dense : DenseRange B := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) x) (Eventually.of_forall fun s => ?_)
  refine ⟨∑ n ∈ s, Finsupp.single (n, x n) (1 : ℝ), ?_⟩
  simp only [map_sum, B, Finsupp.linearCombination_single, one_smul]

variable (T : Triangle)

private def traces : Coeff →ₗ[ℝ] BoundarySpace :=
  Finsupp.linearCombination ℝ (fun i => T.X i.1 i.2)

private def fluxes : Coeff →ₗ[ℝ] BoundarySpace :=
  Finsupp.linearCombination ℝ (fun i => T.Y i.1 i.2)

private lemma pairing (u v : Coeff) : ⟪T.fluxes u, T.traces v⟫ = ⟪B u, B v⟫ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, inner_add_left, inner_add_left, h, k]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, inner_add_right, inner_add_right, h, k]
    | single j b =>
      simp only [fluxes, traces, B, Finsupp.linearCombination_single, real_inner_smul_left,
        real_inner_smul_right, T.dual]

variable {T} {e : HilbertBasis ℕ ℝ BoundarySpace} {σ : ℕ → ℝ}

private lemma basis_mean (he : ∀ᵐ s ∂ds, e 0 s = 1) (j : ℕ) :
    (∫ s, e (j + 1) s ∂ds) = 0 := by
  rw [← inner_one he]
  simp [orthonormal_iff_ite.mp e.orthonormal]

private lemma finite_eigen {x : BoundarySpace} {d : ℝ}
    (he : T.WeakMode d x) (hx : (∫ s, x s ∂ds) = 0) (hd : 0 < d) (u : Coeff) :
    ⟪x, T.traces u⟫ = π / (T.L * d) * ⟪x, T.fluxes u⟫ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, inner_add_right, inner_add_right, h, k, mul_add]
  | single i a =>
    simp only [fluxes, traces, Finsupp.linearCombination_single, real_inner_smul_right,
      T.eigen _ _ he hx hd.ne']
    ring

private lemma bounded (hp : 0 < σ 1) (hm : Monotone σ) (he : ∀ᵐ s ∂ds, e 0 s = 1)
    (hw : ∀ j : ℕ, T.WeakMode (σ (j + 1)) (e (j + 1))) :
    ∃ C, ∀ u, ‖T.traces u‖ ≤ C * ‖B u‖ := by
  have hpos := T.pos
  refine ⟨√(π / (T.L * σ 1)), fun u => ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, sq_sqrt (by positivity),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← T.pairing]
  refine hasSum_le (fun j => ?_) (e.hasSum_inner_mul_inner _ _)
    ((e.hasSum_inner_mul_inner _ _).mul_left _)
  cases j with
  | zero =>
    have hz : ⟪T.traces u, e 0⟫ = 0 := by
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add _ _ h k => rw [map_add, inner_add_left, h, k, zero_add]
      | single i a =>
        rw [traces, Finsupp.linearCombination_single, real_inner_smul_left, inner_one he,
          X_zero, mul_zero]
    simp [real_inner_comm (T.traces u) (e 0), hz]
  | succ j =>
    have hσ := hm (show 1 ≤ j + 1 by omega)
    have hl := hp.trans_le hσ
    have hle := div_le_div_of_nonneg_left pi_pos.le (mul_pos hpos hp)
      (mul_le_mul_of_nonneg_left hσ hpos.le)
    rw [real_inner_comm (e (j + 1)) (T.traces u), real_inner_comm (e (j + 1)) (T.fluxes u),
      finite_eigen (hw j) (basis_mean he j) hl]
    convert! mul_le_mul_of_nonneg_right hle
      (mul_nonneg (div_pos pi_pos (mul_pos hpos hl)).le (sq_nonneg ⟪e (j + 1), T.fluxes u⟫))
      using 1 <;> ring

lemma adjoint_Y {S : Harmonics →L[ℝ] BoundarySpace}
    (hS : ∀ n z, S (lp.single 2 n z) = T.X n z) (n : ℕ) (z : ℂ) :
    adjoint S (T.Y n z) = lp.single 2 n z := by
  apply lp.ext
  funext m
  apply ext_inner_left ℝ
  intro w
  rw [← lp.inner_single_left m w (adjoint S (T.Y n z)), adjoint_inner_right, hS,
    real_inner_comm (T.Y n z), T.dual, real_inner_comm (lp.single 2 m w : Harmonics),
    lp.inner_single_left]

private lemma operators (hp : 0 < σ 1) (hm : Monotone σ) (he : ∀ᵐ s ∂ds, e 0 s = 1)
    (hw : ∀ j : ℕ, T.WeakMode (σ (j + 1)) (e (j + 1))) :
    ∃ S : Harmonics →L[ℝ] BoundarySpace, (∀ n z, S (lp.single 2 n z) = T.X n z) ∧
      adjoint S (e 0) = 0 ∧ ∀ n z, adjoint S (T.Y n z) = lp.single 2 n z := by
  let S := T.traces.extendOfNorm B
  have hS (n : ℕ) (z : ℂ) : S (lp.single 2 n z) = T.X n z := by
    have hh := LinearMap.extendOfNorm_eq dense (bounded hp hm he hw) (Finsupp.single (n,z) 1)
    simpa only [S, traces, B, Finsupp.linearCombination_single, one_smul] using hh
  refine ⟨S, hS, ?_, adjoint_Y hS⟩
  apply lp.ext
  funext n
  apply ext_inner_left ℝ
  intro z
  rw [← lp.inner_single_left n z (adjoint S (e 0)), adjoint_inner_right, hS,
    inner_one he, T.X_zero]
  exact (inner_zero_right z).symm

variable {r t : ℝ} {x y : BoundarySpace}

lemma WeakMode.mean_zero (hx : T.WeakMode r x) (hr : r ≠ 0) : (∫ s, x s ∂ds) = 0 := by
  have h := hx.green (f := fun _ => 1) (fun _ _ => analyticAt_const)
  simpa [integral_complex_ofReal,hr] using h.symm

private lemma lift_mode {S : Harmonics →L[ℝ] BoundarySpace} {c : BoundarySpace}
    (he : ∀ᵐ s ∂ds, c s = 1) (hS : ∀ n z, S (lp.single 2 n z) = T.X n z)
    (hC : adjoint S c = 0) (hY : ∀ n z, adjoint S (T.Y n z) = lp.single 2 n z)
    (hx : T.WeakMode r x) (hr : r ≠ 0) :
    ∃ u : Harmonics, S u = x ∧ ∀ v, π * ⟪u, v⟫ = T.L * r * ⟪x, S v⟫ := by
  let d := T.L * r
  have hd : d ≠ 0 := mul_ne_zero T.pos.ne' hr
  let u := (d / π) • adjoint S x
  have hu (v : Harmonics) : π * ⟪u, v⟫ = d * ⟪x, S v⟫ := by
    rw [show u = _ from rfl, real_inner_smul_left, adjoint_inner_left,
      ← mul_assoc, mul_div_cancel₀ _ pi_ne_zero]
  refine ⟨u, sub_eq_zero.mp (T.Y_total _ ?_ (fun n z => ?_)), hu⟩
  · rw [← inner_one he, inner_sub_left, ← adjoint_inner_right, hC, inner_zero_right,
      inner_one he, hx.mean_zero hr, sub_self]
  · apply mul_left_cancel₀ pi_ne_zero
    rw [inner_sub_left, mul_sub, ← adjoint_inner_right, hY, hu, hS,
      T.eigen _ _ hx (hx.mean_zero hr) hr, ← mul_assoc d,
      show d * (π / (T.L * r)) = π from mul_div_cancel₀ _ hd, sub_self, mul_zero]

theorem Spectrum.nonzero_orthogonal (hs : T.Spectrum σ) (hx : T.WeakMode r x)
    (hy : T.WeakMode t y) (hr : r ≠ 0) (ht : t ≠ 0) (hne : r ≠ t) : ⟪x,y⟫ = 0 := by
  obtain ⟨-, hp, hm, e, he, hw⟩ := hs
  obtain ⟨S, hS, hC, hY⟩ := operators hp hm he hw
  obtain ⟨u,hu,hu'⟩ := lift_mode he hS hC hY hx hr
  obtain ⟨v,hv,hv'⟩ := lift_mode he hS hC hY hy ht
  have h := congrArg (π * ·) (real_inner_comm v u)
  rw [hu' v, hv' u, hu, hv, real_inner_comm x y, mul_assoc, mul_assoc] at h
  exact (mul_eq_mul_right_iff.mp (mul_left_cancel₀ T.pos.ne' h)).resolve_left hne

theorem Spectrum.harmonic (hs : T.Spectrum σ) : SteklovSpectrum T.angles.circlePoint T.L σ := by
  obtain ⟨h₀, hp, hm, e, he, hw⟩ := hs
  obtain ⟨S, hS, hC, hY⟩ := operators hp hm he hw
  refine ⟨h₀, hp, hm, S, e, fun n z => ?_, he, fun j =>
    lift_mode he hS hC hY (hw j) (hp.trans_le (hm (by omega))).ne'⟩
  rw [hS]; exact T.X_ae n z

end TriangleTrace.Triangle
