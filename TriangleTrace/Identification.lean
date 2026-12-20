module

public import TriangleTrace.Enumeration

/-! The converse: the Cartesian tests introduce no spurious boundary modes.
For every spectral parameter, a complete weak basis contains exactly as
many vectors at that parameter as the H¹ eigenspace has dimensions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Module
open scoped RealInnerProductSpace

namespace TriangleTrace.Triangle

variable {T : Triangle} {x : BoundarySpace} {r : ℝ} {σ : ℕ → ℝ}

theorem weak_iff_mem : T.WeakMode r x ↔ x ∈ T.modes r := by
  refine ⟨fun hx => ?_, modes_weak⟩
  by_cases hr : r = 0
  · subst r; rw [T.modes_zero]; exact T.zero_span hx
  obtain ⟨_,hs⟩ := T.exists_spectrum
  obtain ⟨b,hb,hu⟩ := T.eigenbasis
  refine (T.modes r).isClosed_of_finiteDimensional.mem_of_tendsto (b.hasSum_repr x)
    (Eventually.of_forall fun s => (T.modes r).sum_mem fun i _ => ?_)
  by_cases h : i.1 = r
  · exact (T.modes r).smul_mem _ (h ▸ hb i)
  have ho : ⟪b i,x⟫ = 0 := by
    by_cases hz : i.1 = 0
    · rw [hu i hz, real_inner_comm, inner_one unit_ae, hx.mean_zero hr]
    exact hs.nonzero_orthogonal (modes_weak (hb i)) hx hz hr h
  rw [HilbertBasis.repr_apply_apply, ho, zero_smul]
  exact Submodule.zero_mem _

private lemma fiber_basis (b : HilbertBasis ℕ ℝ BoundarySpace)
    (hb : ∀ i, b i ∈ T.modes (σ i)) (r : ℝ) :
    Nonempty ({i // σ i = r} ≃ Fin (T.multiplicity r)) := by
  let v (i : {i // σ i = r}) : T.modes r := ⟨b i, by simpa only [i.property] using hb i⟩
  have ho : Orthonormal ℝ v := by
    refine ⟨fun i => b.orthonormal.norm_eq_one _,fun i j h => ?_⟩
    exact b.orthonormal.inner_eq_zero (Subtype.val_injective.ne h)
  have := ho.linearIndependent.finite
  let _ := Fintype.ofFinite {i // σ i = r}
  have ht : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    apply Subtype.ext
    change y.val = 0
    apply b.repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    rw [HilbertBasis.repr_apply_apply]
    by_cases h : σ n = r
    · exact (Submodule.mem_orthogonal _ _).mp hy (v ⟨n,h⟩)
        (Submodule.subset_span (mem_range_self _))
    exact modes_orthogonal (hb n) y.property h
  let e := OrthonormalBasis.mkOfOrthogonalEqBot ho ht
  exact ⟨Fintype.equivFinOfCardEq ((T.multiplicity_eq r).trans
    (finrank_eq_card_basis e.toBasis)).symm⟩

/-- Equivalence of the complete weak spectrum and the ordered list of
variational eigenvalues, for each triangle separately. -/
theorem spectrum_iff : T.Spectrum σ ↔ Enumerates T.multiplicity σ := by
  refine ⟨?_,spectrum_of_enumerates⟩
  rintro ⟨hz,-,hm,b,h₀,hw⟩
  have hb (i : ℕ) : b i ∈ T.modes (σ i) := by
    cases i with
    | zero =>
      have he : b 0 = unitTrace := Lp.ext (Filter.EventuallyEq.trans h₀
        (Filter.EventuallyEq.symm unit_ae))
      rw [hz,he]; exact T.unit_mem
    | succ n => exact weak_iff_mem.mp (hw n)
  let f (r) := Classical.choice (fiber_basis b hb r)
  exact ⟨hm, (Equiv.sigmaFiberEquiv σ).symm.trans (Equiv.sigmaCongrRight f), fun _ => rfl⟩

end TriangleTrace.Triangle
