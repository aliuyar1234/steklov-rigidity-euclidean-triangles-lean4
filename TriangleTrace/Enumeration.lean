module

public import TriangleTrace.Modes
import Mathlib.Order.OrderIsoNat

/-! Enumerate the copies of each eigenvalue, using only its multiplicity.
The basis choices are made separately on each triangle. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

namespace TriangleTrace

/-- One index for each copy of each value, including 0. -/
abbrev Entries (m : ℝ → ℕ) := Σ r : ℝ, Fin (m r)

/-- A list in nondecreasing order with exactly `m r` occurrences of each `r`. -/
def Enumerates (m : ℝ → ℕ) (σ : ℕ → ℝ) : Prop :=
  Monotone σ ∧ ∃ j : ℕ ≃ Entries m, ∀ n, (j n).1 = σ n

private lemma enumerate {m : ℝ → ℕ} [Infinite (Entries m)]
    (hf : ∀ R, {i : Entries m | i.1 ≤ R}.Finite) : ∃ σ, Enumerates m σ := by
  let key (i : Entries m) := toLex (i.1,i.2.val)
  have hi : Function.Injective key := by
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    obtain ⟨e,f⟩ := Prod.mk.inj (toLex.injective h)
    dsimp at e f
    subst s
    rw [Fin.ext f]
  let _ := LinearOrder.lift' key hi
  have hm : Monotone (fun i : Entries m => i.1) :=
    fun i j h => Prod.Lex.monotone_fst (key i) (key j) h
  let k (i : Entries m) := (Iic i).ncard
  have hk : StrictMono k := fun i j h => ncard_lt_ncard (Iic_ssubset_Iic.mpr h)
    ((hf j.1).subset fun _ hx => hm hx)
  have : Infinite (range k) := (infinite_range_of_injective hk.injective).to_subtype
  let e := (Nat.Subtype.orderIsoOfNat (range k)).trans (hk.orderIso k).symm
  exact ⟨fun n => (e n).1, hm.comp e.monotone,e.toEquiv, fun _ => rfl⟩

namespace Triangle

variable (T : Triangle)

private lemma frame (r : ℝ) : ∃ v : Fin (T.multiplicity r) → BoundarySpace,
    Orthonormal ℝ v ∧ (∀ i, v i ∈ T.modes r) ∧ T.modes r ≤ Submodule.span ℝ (range v) ∧
    (r = 0 → ∀ i, v i = unitTrace) := by
  by_cases hr : r = 0
  · subst r
    rw [T.zero_simple]
    refine ⟨fun _ => unitTrace, ⟨fun _ => unit_norm,fun i j h => (h (Subsingleton.elim i j)).elim⟩,
      fun _ => T.unit_mem,?_,fun _ _ => rfl⟩
    simp [T.modes_zero]
  let b := (stdOrthonormalBasis ℝ (T.modes r)).reindex (finCongr (T.multiplicity_eq r).symm)
  refine ⟨(T.modes r).subtype ∘ b,b.orthonormal.comp_linearIsometry (T.modes r).subtypeₗᵢ,
    fun i => (b i).property, ?_,fun h => (hr h).elim⟩
  have hb := b.toBasis.span_eq
  rw [OrthonormalBasis.coe_toBasis] at hb
  rw [range_comp, ← Submodule.map_span,hb,Submodule.map_subtype_top]

theorem eigenbasis : ∃ b : HilbertBasis (Entries T.multiplicity) ℝ BoundarySpace,
    (∀ i, b i ∈ T.modes i.1) ∧ ∀ i, i.1 = 0 → b i = unitTrace := by
  choose v hv hm hs hz using T.frame
  let w (i : Entries T.multiplicity) := v i.1 i.2
  have ho : Orthonormal ℝ w := by
    refine ⟨fun i => (hv i.1).norm_eq_one _,?_⟩
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    by_cases e : r = s
    · subst s
      exact (hv r).inner_eq_zero (show i ≠ j from fun he => h (by rw [he]))
    · exact modes_orthogonal (hm r i) (hm s j) e
  have ht : (Submodule.span ℝ (range w))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr (le_trans (Submodule.orthogonal_le ?_) T.modes_total.le)
    refine iSup_le fun r => (hs r).trans (Submodule.span_mono ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨r,i⟩,rfl⟩
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot ho ht,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact ⟨fun i => hm i.1 i.2,fun i h => hz i.1 h i.2⟩

theorem exists_enumeration : ∃ σ, Enumerates T.multiplicity σ := by
  obtain ⟨b,hb,-⟩ := T.eigenbasis
  have := T.infinite_basis b
  exact enumerate (T.finite_sublevel b.orthonormal hb)

variable {T} {σ : ℕ → ℝ}

theorem spectrum_of_enumerates (h : Enumerates T.multiplicity σ) : T.Spectrum σ := by
  obtain ⟨hm,j,hj⟩ := h
  obtain ⟨b,hb,hu⟩ := T.eigenbasis
  have hn (n) : 0 ≤ σ n := by
    rw [← hj n]
    exact modes_nonneg (hb _) (b.orthonormal.ne_zero _)
  have hz : σ 0 = 0 := by
    obtain ⟨n,he⟩ := j.surjective ⟨0,⟨0,by rw [T.zero_simple]; exact zero_lt_one⟩⟩
    apply le_antisymm _ (hn _)
    exact (hm (Nat.zero_le n)).trans_eq (by rw [← hj,he])
  have hp : 0 < σ 1 := by
    refine (hn 1).lt_of_ne fun h' => ?_
    have hs : Subsingleton (Fin (T.multiplicity 0)) := by rw [T.zero_simple]; infer_instance
    have eq (i k : Entries T.multiplicity) (hi : i.1 = 0) (hk : k.1 = 0) : i = k := by
      rcases i with ⟨r,i⟩
      rcases k with ⟨s,k⟩
      dsimp at hi hk
      subst r s
      rw [Subsingleton.elim i k]
    exact zero_ne_one (j.injective (eq _ _ ((hj 0).trans hz) ((hj 1).trans h'.symm)))
  refine ⟨hz,hp,hm,b.reindex j.symm,?_,fun n => ?_⟩
  · rw [HilbertBasis.reindex_apply, Equiv.symm_symm, hu _ ((hj 0).trans hz)]
    exact unit_ae
  rw [HilbertBasis.reindex_apply, Equiv.symm_symm, ← hj]
  exact modes_weak (hb _)

theorem exists_spectrum (T : Triangle) : ∃ σ, T.Spectrum σ :=
  T.exists_enumeration.imp fun _ => spectrum_of_enumerates

theorem common_spectrum {U : Triangle} (h : ∀ r, T.multiplicity r = U.multiplicity r) :
    ∃ σ, T.Spectrum σ ∧ U.Spectrum σ := by
  obtain ⟨σ,hσ⟩ := T.exists_enumeration
  exact ⟨σ,spectrum_of_enumerates hσ,spectrum_of_enumerates (by rwa [← funext h])⟩

end Triangle
end TriangleTrace
