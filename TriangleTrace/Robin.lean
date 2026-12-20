module

public import TriangleTrace.Rellich
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The energy plus the boundary norm gives a complete Hilbert norm.
Solve the Robin problem in that norm. Its boundary operator is compact,
symmetric and injective. The trace preserves all Steklov multiplicities. -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap Module
open scoped RealInnerProductSpace NNReal

namespace TriangleTrace.Triangle

variable (T : Triangle)

private def J : T.H1 →L[ℝ] WithLp 2 (Lp ℂ 2 T.area × BoundarySpace) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (T.gradient.prod T.tr)

private theorem coercive : ∃ K : ℝ≥0, AntilipschitzWith K T.J := by
  obtain ⟨C,hC,h⟩ := T.estimates
  have hL := T.pos
  let A := 1 + C^2 + T.L*C
  have hA : 0 < A := by unfold A; positivity
  refine ⟨⟨Real.sqrt A, Real.sqrt_nonneg _⟩, T.J.antilipschitz_of_bound fun w => ?_⟩
  change ‖w.val‖ ≤ Real.sqrt A * ‖T.J w‖
  rw [Prod.norm_def, Prod.norm_def w.val.2]
  change max ‖w.val.1‖ (max ‖T.gradient w‖ ‖T.tr w‖) ≤ _
  have h₁ := (h w 1 zero_lt_one).2
  have hg := sq_nonneg ‖T.gradient w‖
  have ht := sq_nonneg ‖T.tr w‖
  have h₂ := mul_nonneg (sq_nonneg C) (add_nonneg hg ht)
  have h₃ := mul_nonneg (mul_pos hL hC).le (add_nonneg hg ht)
  have h₄ := mul_nonneg (sq_nonneg C) ht
  have h₅ := mul_nonneg (mul_pos hL hC).le hg
  have hh : (Real.sqrt A * ‖T.J w‖)^2 = (1 + C^2 + T.L*C) * (‖T.gradient w‖^2 + ‖T.tr w‖^2) := by
    rw [mul_pow,Real.sq_sqrt hA.le, WithLp.prod_norm_sq_eq_of_L2]; rfl
  refine max_le ?_ (max_le ?_ ?_) <;>
    apply le_of_sq_le_sq _ (by positivity) <;> rw [hh] <;> linarith [sq_nonneg ‖w.val.1‖]

lemma energy_zero {w : T.H1}
    (hw : ⟪T.gradient w,T.gradient w⟫ + ⟪T.tr w,T.tr w⟫ = 0) : w = 0 := by
  obtain ⟨_,h⟩ := T.coercive
  apply h.injective
  rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), WithLp.prod_inner_apply]
  exact hw

private lemma solve : ∃ S : BoundarySpace →L[ℝ] T.H1, ∀ e v,
    ⟪T.gradient (S e),T.gradient v⟫ + ⟪T.tr (S e),T.tr v⟫ = ⟪e,T.tr v⟫ := by
  obtain ⟨_,h⟩ := T.coercive
  have : CompleteSpace T.J.toLinearMap.range :=
    (h.isClosed_range T.J.uniformContinuous).completeSpace_coe
  let U := ContinuousLinearEquiv.ofBijective T.J.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun _ _ he => h.injective (congrArg Subtype.val he))
    T.J.toLinearMap.range_rangeRestrict
  let R := T.tr.comp U.symm.toContinuousLinearMap
  refine ⟨U.symm.toContinuousLinearMap.comp (adjoint R), fun e v => ?_⟩
  have hi (w v : T.H1) : ⟪U w,U v⟫ =
      ⟪T.gradient w,T.gradient v⟫ + ⟪T.tr w,T.tr v⟫ := by
    rw [Submodule.coe_inner, WithLp.prod_inner_apply]; rfl
  rw [← hi, comp_apply, ContinuousLinearEquiv.coe_coe, U.apply_symm_apply,
    adjoint_inner_left]
  simp [R]

/-- Traces of the entire variational eigenspace, including zero. -/
def modes (σ : ℝ) : Submodule ℝ BoundarySpace :=
  LinearMap.range (T.tr.toLinearMap.domRestrict (T.variational σ))

variable {T} {σ τ : ℝ} {x y : BoundarySpace}

lemma mem_modes : x ∈ T.modes σ ↔ ∃ w ∈ T.variational σ, T.tr w = x := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,w.property,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩

lemma modes_weak (hx : x ∈ T.modes σ) : T.WeakMode σ x := by
  obtain ⟨w,hw,rfl⟩ := mem_modes.mp hx
  exact variational_weak hw

lemma modes_nonneg (hx : x ∈ T.modes σ) (h : x ≠ 0) : 0 ≤ σ := by
  obtain ⟨w,hw,rfl⟩ := mem_modes.mp hx
  have he := hw w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left
    (he ▸ sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))) T.pos

lemma modes_orthogonal (hx : x ∈ T.modes σ) (hy : y ∈ T.modes τ) (hne : σ ≠ τ) :
    ⟪x,y⟫ = 0 := by
  obtain ⟨w,hw,rfl⟩ := mem_modes.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_modes.mp hy
  have hh := real_inner_comm (T.gradient v) (T.gradient w)
  rw [hw v,hv w,real_inner_comm (T.tr w),mul_assoc,mul_assoc] at hh
  exact (mul_eq_mul_right_iff.mp (mul_left_cancel₀ T.pos.ne' hh)).resolve_left hne

def traceEquiv (T : Triangle) (σ : ℝ) : T.variational σ ≃ₗ[ℝ] T.modes σ := by
  apply LinearEquiv.ofInjective
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro w hw
  change T.tr w = 0 at hw
  apply Subtype.ext
  apply T.energy_zero
  rw [w.property w, hw, inner_zero_left, mul_zero, zero_add]

theorem robin (T : Triangle) : ∃ K : BoundarySpace →L[ℝ] BoundarySpace,
    IsCompactOperator K ∧ K.toLinearMap.IsSymmetric ∧ Function.Injective K ∧
    ∀ σ x, x ∈ T.modes σ ↔ (1 + T.L*σ) • K x = x := by
  obtain ⟨S,h⟩ := T.solve
  let K := T.tr.comp S
  refine ⟨K, T.compact_trace.comp_clm S, ?_, ?_, ?_⟩
  · intro x y
    change ⟪T.tr (S x),y⟫ = ⟪x,T.tr (S y)⟫
    rw [real_inner_comm, ← h y (S x), ← h x (S y), real_inner_comm (T.gradient (S x)),
      real_inner_comm (T.tr (S x))]
  · refine (injective_iff_map_eq_zero K).mpr ?_
    intro e he
    have hz : S e = 0 := T.energy_zero ((h e (S e)).trans (by rw [show T.tr (S e) = 0 from he,
      inner_zero_right]))
    exact tr_total fun v => by rw [← h, hz]; simp
  intro σ x
  rw [mem_modes]
  constructor
  · rintro ⟨w,hw,rfl⟩
    let z := (1 + T.L*σ) • S (T.tr w) - w
    have hz (v : T.H1) : ⟪T.gradient z,T.gradient v⟫ + ⟪T.tr z,T.tr v⟫ = 0 := by
      unfold z
      rw [map_sub, map_smul, map_sub, map_smul, inner_sub_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, hw v]
      linear_combination (1 + T.L*σ) * h (T.tr w) v
    exact (map_smul T.tr _ _).symm.trans (congrArg T.tr (sub_eq_zero.mp (T.energy_zero (hz z))))
  · intro he
    let w := (1 + T.L*σ) • S x
    have hw : T.tr w = x := (map_smul T.tr _ _).trans he
    refine ⟨w,fun v => ?_,hw⟩
    rw [hw, show w = _ from rfl, map_smul, real_inner_smul_left]
    have hh := congrArg (fun y => ⟪y,T.tr v⟫) he
    rw [real_inner_smul_left] at hh
    change (1+T.L*σ) * ⟪T.tr (S x),T.tr v⟫ = _ at hh
    linear_combination (1 + T.L*σ) * h x v - hh

end TriangleTrace.Triangle
