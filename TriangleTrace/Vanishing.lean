module

public import TriangleTrace.Rolle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! For a smooth square matrix, the determinant vanishes at least to
the dimension of the kernel. Extend kernel vectors to a constant basis,
then count the vanishing factors in each permutation term. -/

@[expose] public section
noncomputable section
open Finset Module
open scoped ContDiff Matrix

namespace TriangleTrace

variable {ι : Type} [DecidableEq ι] {x : ℝ} {k : ℕ}

private lemma product_zero {g : ι → ℝ → ℂ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {s t : Finset ι} (hst : t ⊆ s) (ht : ∀ i ∈ t, g i x = 0) (hk : k < t.card) :
    iteratedDeriv k (fun y => ∏ i ∈ s, g i y) x = 0 := by
  induction t using Finset.induction_on generalizing s k with
  | empty => simp at hk
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi] at hk
    obtain ⟨his,hts⟩ := insert_subset_iff.mp hst
    have hh : ContDiff ℝ ∞ (fun y => ∏ j ∈ s.erase i, g j y) := contDiff_prod (fun j _ => hg j)
    simp_rw [← mul_prod_erase s (fun j => g j _) his]
    rw [iteratedDeriv_fun_mul ((hg i).contDiffAt.of_le (by simp)) (hh.contDiffAt.of_le (by simp))]
    apply sum_eq_zero
    intro n hn'
    rw [mem_range] at hn'
    by_cases hn : n = 0
    · simp [hn,ht i (mem_insert_self _ _)]
    rw [ih (subset_erase.mpr ⟨hts,hi⟩) (fun j hj => ht j (mem_insert_of_mem hj))
      (show k-n < t.card by omega),mul_zero]

variable [Fintype ι] {A : ℝ → Matrix ι ι ℂ}

lemma det_smooth (ha : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) :
    ContDiff ℝ ∞ (fun y => (A y).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ha (σ i) i)

private lemma columns_zero (ha : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j))
    {t : Finset ι} (ht : ∀ j ∈ t, ∀ i, A x i j = 0) (hk : k < t.card) :
    iteratedDeriv k (fun y => (A y).det) x = 0 := by
  simp only [Matrix.det_apply']
  rw [iteratedDeriv_fun_sum]
  · apply sum_eq_zero
    intro σ _
    rw [iteratedDeriv_const_mul_field,product_zero (fun i => ha (σ i) i) (subset_univ t)
      (fun j hj => ht j hj (σ j)) hk,mul_zero]
  intro σ _
  exact (contDiff_const.mul (contDiff_prod fun i _ => ha (σ i) i)).contDiffAt.of_le (by simp)

lemma det_zero {J : Type} [Fintype J] {v : J → ι → ℂ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) (hv : LinearIndependent ℂ v)
    (hz : ∀ j, A x *ᵥ v j = 0) (hk : k < Fintype.card J) :
    iteratedDeriv k (fun y => (A y).det) x = 0 := by
  let b := Basis.extend hv.linearIndepOn_id
  let w := b.reindex (b.indexEquiv (Pi.basisFun ℂ ι))
  have hw : Set.range v ⊆ Set.range w := by
    rw [Basis.range_reindex,Basis.range_extend]
    exact Basis.subset_extend _
  choose f hf using fun j => hw (Set.mem_range_self j)
  have hi : Function.Injective f := fun j l h => hv.injective ((hf j).symm.trans (h ▸ hf l))
  let B : Matrix ι ι ℂ := Matrix.of fun i j => w j i
  have hB : B.det ≠ 0 := ((B.isUnit_iff_isUnit_det).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp w.linearIndependent)).ne_zero
  have hc (i j) : ContDiff ℝ ∞ (fun y => (A y * B) i j) := by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (ha i l).mul contDiff_const
  have hh : ∀ l ∈ univ.image f, ∀ i, (A x * B) i l = 0 := by
    intro l hl i
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    change (A x *ᵥ w (f j)) i = 0
    rw [hf,hz]; rfl
  have hh' := columns_zero hc hh (show k < (univ.image f).card by
    rwa [card_image_of_injective _ hi,card_univ])
  simp only [Matrix.det_mul,iteratedDeriv_mul_const_field] at hh'
  exact (mul_eq_zero.mp hh').resolve_right hB

private lemma iterated_re {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv k (fun y => (f y).re) = fun y => (iteratedDeriv k f y).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext y
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      ((h.differentiable_iteratedDeriv k (by simp) y).hasDerivAt)).deriv

theorem weighted_det_zero {J : Type} [Fintype J] {v : J → ι → ℂ} {w : ℝ → ℂ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) (hw : ContDiff ℝ ∞ w)
    (hv : LinearIndependent ℂ v) (hz : ∀ j, A x *ᵥ v j = 0) (hk : k < Fintype.card J) :
    iteratedDeriv k (fun y => (w y * (A y).det).re) x = 0 := by
  have hd := det_smooth ha
  rw [iterated_re (hw.mul hd)]
  dsimp only
  rw [iteratedDeriv_fun_mul (hw.contDiffAt.of_le (by simp))
    (hd.contDiffAt.of_le (by simp))]
  rw [sum_eq_zero,Complex.zero_re]
  intro i _
  rw [det_zero ha hv hz (show k-i < Fintype.card J by omega),mul_zero]

end TriangleTrace
