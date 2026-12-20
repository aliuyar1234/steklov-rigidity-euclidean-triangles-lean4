module

public import TriangleTrace.Gauss

/-! Sobolev space on a closed triangle, by completion. We retain the trace
as a third coordinate. The trace estimates will show that this gives the
ordinary H¹ topology. The variational multiplicity needs no eigenbasis. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open Complex (I)
open scoped RealInnerProductSpace

namespace TriangleTrace.Triangle

variable (T : Triangle)

def area := (volume : Measure ℂ).restrict T.domain

instance : IsFiniteMeasure T.area := isFiniteMeasure_restrict.mpr
  ((measure_mono (show T.domain ⊆ T.hull from interior_subset)).trans_lt
    T.hull_compact.measure_lt_top).ne

lemma area_mem : ∀ᵐ z ∂T.area, z ∈ T.hull :=
  (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hz => interior_subset hz

lemma area_L2 {E : Type} [NormedAddCommGroup E] {f : ℂ → E} (hf : ContinuousOn f T.hull) :
    MemLp f 2 T.area := by
  obtain ⟨C,hC⟩ := T.hull_compact.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono interior_subset).aestronglyMeasurable
    isOpen_interior.measurableSet) C (T.area_mem.mono fun _ hz => hC _ hz)

def Regular (u : ℂ → ℝ) := ∀ z ∈ T.hull, ContDiffAt ℝ 1 u z

def grad (u : ℂ → ℝ) (z : ℂ) : ℂ := ⟨fderiv ℝ u z 1, fderiv ℝ u z I⟩

abbrev Fields := Lp ℝ 2 T.area × Lp ℂ 2 T.area × BoundarySpace

variable {T} {u v : ℂ → ℝ}

lemma Regular.cont (hu : T.Regular u) : ContinuousOn u T.hull :=
  fun _ hz => (hu _ hz).continuousAt.continuousWithinAt

lemma Regular.grad_cont (hu : T.Regular u) : ContinuousOn (grad u) T.hull := by
  intro z hz
  have h := (hu z hz).continuousAt_fderiv one_ne_zero
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp_continuousWithinAt
    ((h.clm_apply (continuousAt_const (y := (1:ℂ)))).prodMk
      (h.clm_apply (continuousAt_const (y := I)))).continuousWithinAt

lemma Regular.sub (hu : T.Regular u) (hv : T.Regular v) : T.Regular (u-v) :=
  fun z hz => (hu z hz).sub (hv z hz)

variable (T)

def smooth : Submodule ℝ T.Fields where
  carrier := {w | ∃ u, T.Regular u ∧ ⇑w.1 =ᵐ[T.area] u ∧ ⇑w.2.1 =ᵐ[T.area] grad u ∧
    ⇑w.2.2 =ᵐ[ds] fun s => u (T.path s)}
  zero_mem' := by
    refine ⟨0, fun _ _ => contDiffAt_const, Lp.coeFn_zero .., ?_, Lp.coeFn_zero ..⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 T.area] with z hz
    change (0 : Lp ℂ 2 T.area) z = _
    rw [hz]
    apply Complex.ext <;> simp [grad]
  add_mem' := by
    rintro x y ⟨u,hu,hx,hg,he⟩ ⟨v,hv,hy,hk,hb⟩
    refine ⟨u+v, fun z hz => (hu z hz).add (hv z hz),
      (Lp.coeFn_add _ _).trans (hx.add hy), (Lp.coeFn_add _ _).trans ?_,
      (Lp.coeFn_add _ _).trans (he.add hb)⟩
    filter_upwards [T.area_mem, hg, hk] with z hz h₁ h₂
    rw [Pi.add_apply, h₁, h₂]
    unfold grad
    rw [fderiv_add ((hu _ hz).differentiableAt one_ne_zero)
      ((hv _ hz).differentiableAt one_ne_zero)]
    rfl
  smul_mem' := by
    rintro c x ⟨u,hu,hx,hg,he⟩
    refine ⟨c • u, fun z hz => (hu z hz).const_smul c,
      (Lp.coeFn_smul c _).trans (hx.const_smul c), (Lp.coeFn_smul c _).trans ?_,
      (Lp.coeFn_smul c _).trans (he.const_smul c)⟩
    filter_upwards [T.area_mem, hg] with z hz h₁
    rw [Pi.smul_apply, h₁, grad, grad, fderiv_const_smul ((hu _ hz).differentiableAt one_ne_zero)]
    apply Complex.ext <;> simp [Complex.real_smul]

/-- Closure of `(u, ∇u, u|∂T)` for functions C¹ near the closed triangle. -/
def H1 : Submodule ℝ T.Fields := T.smooth.topologicalClosure

instance : CompleteSpace T.H1 := T.smooth.isClosed_topologicalClosure.completeSpace_coe

def gradient : T.H1 →L[ℝ] Lp ℂ 2 T.area :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp T.H1.subtypeL)

def tr : T.H1 →L[ℝ] BoundarySpace :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp T.H1.subtypeL)

/-- The full unweighted Steklov eigenspace; test against every H¹ function. -/
def variational (σ : ℝ) : Submodule ℝ T.H1 where
  carrier := {u | ∀ v : T.H1, ⟪T.gradient u, T.gradient v⟫ = T.L * σ * ⟪T.tr u, T.tr v⟫}
  zero_mem' := by intro v; simp
  add_mem' := by
    intro x y hx hy v
    rw [map_add, map_add, inner_add_left, inner_add_left, hx v, hy v, mul_add]
  smul_mem' := by
    intro c x hx v
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, hx v, mul_left_comm]

def multiplicity (σ : ℝ) := Module.finrank ℝ (T.variational σ)

variable {T}

def Regular.lift (hu : T.Regular u) : T.H1 :=
  ⟨((T.area_L2 hu.cont).toLp _, (T.area_L2 hu.grad_cont).toLp _,
    (T.boundary_L2 hu.cont).toLp _), T.smooth.le_topologicalClosure
    ⟨u,hu,(T.area_L2 hu.cont).coeFn_toLp,(T.area_L2 hu.grad_cont).coeFn_toLp,
      (T.boundary_L2 hu.cont).coeFn_toLp⟩⟩

lemma Regular.lift_grad (hu : T.Regular u) :
    ⇑(T.gradient hu.lift) =ᵐ[T.area] grad u := (T.area_L2 hu.grad_cont).coeFn_toLp

lemma Regular.lift_tr (hu : T.Regular u) :
    ⇑(T.tr hu.lift) =ᵐ[ds] fun s => u (T.path s) := (T.boundary_L2 hu.cont).coeFn_toLp

end TriangleTrace.Triangle
