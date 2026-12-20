module

public import TriangleTrace.Robin

/-! Completeness and multiplicities for the variational problem. Compactness
makes bounded spectral intervals finite, even counting all basis vectors. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Module ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TriangleTrace.Triangle

variable (T : Triangle)

instance finite_modes (σ : ℝ) : FiniteDimensional ℝ (T.modes σ) := by
  obtain ⟨K,hK,-,-,h⟩ := T.robin
  by_cases hz : 1+T.L*σ = 0
  · have hb : T.modes σ = ⊥ := (T.modes σ).eq_bot_iff.mpr fun x hx => by
      simpa [hz] using ((h σ x).mp hx).symm
    rw [hb]; infer_instance
  have he : T.modes σ = End.eigenspace K.toLinearMap (1+T.L*σ)⁻¹ := by
    ext x
    rw [h, End.mem_eigenspace_iff, eq_inv_smul_iff₀ hz]; rfl
  rw [he]
  exact finite_dimensional_eigenspace hK _ (inv_ne_zero hz)

instance finite_variational (σ : ℝ) : FiniteDimensional ℝ (T.variational σ) :=
  (T.traceEquiv σ).symm.finiteDimensional

theorem modes_total : (⨆ σ, T.modes σ)ᗮ = ⊥ := by
  obtain ⟨K,hK,hS,hI,h⟩ := T.robin
  refine eq_bot_iff.mpr (le_trans ?_ (orthogonalComplement_iSup_eigenspaces_eq_bot hK hS).le)
  apply Submodule.orthogonal_le
  refine iSup_le fun μ => ?_
  by_cases hz : μ = 0
  · intro x hx
    have he := End.mem_eigenspace_iff.mp hx
    rw [hz, zero_smul] at he
    rw [hI (show K x = K 0 by rw [map_zero]; exact he)]
    exact Submodule.zero_mem _
  refine le_iSup_of_le ((μ⁻¹-1)/T.L) fun x hx => ?_
  have he : K x = μ • x := End.mem_eigenspace_iff.mp hx
  rw [h, he, mul_div_cancel₀ _ T.pos.ne', add_sub_cancel, inv_smul_smul₀ hz]

def unitTrace : BoundarySpace := by
  have := ds_probability
  exact Lp.const 2 ds (1 : ℝ)

lemma unit_ae : ∀ᵐ s ∂ds, unitTrace s = 1 := by
  have := ds_probability
  exact Lp.coeFn_const 2 ds (1 : ℝ)

lemma unit_norm : ‖unitTrace‖ = 1 := by
  have := ds_probability
  simp [unitTrace, Lp.norm_const' _ _ _ (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)]

lemma unit_mem : unitTrace ∈ T.modes 0 := by
  have hu : T.Regular (fun _ => 1) := fun _ _ => contDiffAt_const
  have hg : T.gradient hu.lift = 0 := by
    apply Lp.ext
    filter_upwards [hu.lift_grad,Lp.coeFn_zero ℂ 2 T.area] with z hz h
    rw [hz,h]
    apply Complex.ext <;> simp [grad]
  refine mem_modes.mpr ⟨hu.lift,fun v => ?_,Lp.ext (hu.lift_tr.trans (Filter.EventuallyEq.symm unit_ae))⟩
  rw [hg]; simp

lemma zero_span {x : BoundarySpace} (hx : T.WeakMode 0 x) : x ∈ ℝ ∙ unitTrace := by
  refine Submodule.mem_span_singleton.mpr ⟨⟪x,unitTrace⟫,Eq.symm (sub_eq_zero.mp ?_)⟩
  apply T.Y_total
  · rw [← inner_one unit_ae, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      unit_norm,one_pow,mul_one,sub_self]
  · intro n z
    rw [inner_sub_left, real_inner_smul_left, T.zero_flux n z hx, real_inner_comm (T.Y n z),
      inner_one unit_ae (T.Y n z), T.Y_zero, mul_zero, sub_zero]

theorem modes_zero : T.modes 0 = ℝ ∙ unitTrace :=
  le_antisymm (fun _ hx => T.zero_span (modes_weak hx))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr T.unit_mem)

theorem multiplicity_eq (σ : ℝ) : T.multiplicity σ = finrank ℝ (T.modes σ) :=
  (T.traceEquiv σ).finrank_eq

theorem zero_simple : T.multiplicity 0 = 1 := by
  rw [T.multiplicity_eq,T.modes_zero]
  exact finrank_span_singleton (norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num))

variable {ι : Type}

include T in
lemma infinite_basis (b : HilbertBasis ι ℝ BoundarySpace) : Infinite ι := by
  refine ⟨fun h => ?_⟩
  let _ := Fintype.ofFinite ι
  have := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  have hi : LinearIndependent ℝ (fun n => T.X n 1) := by
    refine LinearIndependent.of_pairwise_dual_eq_zero_one _
      (fun n => (innerSL ℝ (T.Y n 1)).toLinearMap) ?_ ?_
    · intro i j hne
      change ⟪T.Y i 1,T.X j 1⟫ = 0
      rw [T.dual, lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]
    · intro i
      change ⟪T.Y i 1,T.X i 1⟫ = 1
      rw [T.dual, lp.inner_single_left, lp.single_apply, Pi.single_eq_same,
        real_inner_self_eq_norm_sq, norm_one, one_pow]
  exact Infinite.not_finite hi.finite

lemma finite_sublevel {v : ι → BoundarySpace} {r : ι → ℝ} (hv : Orthonormal ℝ v)
    (h : ∀ i, v i ∈ T.modes (r i)) (R : ℝ) : {i | r i ≤ R}.Finite := by
  obtain ⟨K,hK,-,-,hk⟩ := T.robin
  obtain ⟨A,hA,ha⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := K.toLinearMap) hK (1+T.L*R)
  by_contra hi
  let f := Set.Infinite.natEmbedding {i | r i ≤ R} hi
  let j (n : ℕ) := (f n).val
  have hj : Function.Injective j := Subtype.val_injective.comp f.injective
  have hm (n : ℕ) : v (j n) ∈ A := by
    refine ha ⟨(1+T.L*r (j n)) • v (j n),mem_closedBall_zero_iff.mpr ?_,?_⟩
    · have hp := modes_nonneg (h (j n)) (hv.ne_zero _)
      have hL := T.pos
      rw [norm_smul,hv.norm_eq_one,mul_one,Real.norm_of_nonneg (by positivity)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (f n).property hL.le) _
    · rw [map_smul]; exact (hk _ _).mp (h _)
  obtain ⟨a,-,φ,hφ,ht⟩ := hA.tendsto_subseq hm
  have h₁ : ‖a‖ = 1 := tendsto_nhds_unique (ht.norm.congr'
    (Eventually.of_forall fun _ => hv.norm_eq_one _)) tendsto_const_nhds
  have h₀ : ⟪a,a⟫ = 0 := tendsto_nhds_unique ((ht.inner (𝕜 := ℝ)
    (ht.comp (tendsto_add_atTop_nat 1))).congr' (Eventually.of_forall fun n =>
      hv.inner_eq_zero (hj.ne (hφ (Nat.lt_succ_self n)).ne))) tendsto_const_nhds
  simp [h₁] at h₀

end TriangleTrace.Triangle
