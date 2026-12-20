module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! An ordered list of zeros in an interval, including multiplicities.
Equal entries require all corresponding derivatives to vanish. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace TriangleTrace

lemma ultra_limit {α X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {u : Ultrafilter α} {f : α → X} (hf : ∀ᶠ n in (u : Filter α), f n ∈ K) :
    ∃ x ∈ K, Tendsto f (u : Filter α) (𝓝 x) := by
  obtain ⟨x, hx, ht⟩ := hK.ultrafilter_le_nhds' (u.map f) (Ultrafilter.mem_map.mpr hf)
  exact ⟨x, hx, by rwa [Ultrafilter.coe_map] at ht⟩

/-- A necessary condition for a spectral sequence R. A cluster of k+1 indices
at x after translation forces the k-th derivative of the limit to vanish at x. -/
def Clusters (R : ℕ → ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ (u : Ultrafilter ℕ) (t : ℕ → ℝ), ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x, Tendsto (fun n => P (t n + x)) (u : Filter ℕ) (𝓝 (f x))) ∧
    ∀ (j : ℕ → ℕ) (k : ℕ) (x : ℝ), Tendsto j (u : Filter ℕ) atTop →
      Tendsto (fun n => R (j n) - t n) (u : Filter ℕ) (𝓝 x) →
      Tendsto (fun n => R (j n + k) - t n) (u : Filter ℕ) (𝓝 x) → iteratedDeriv k f x = 0

lemma Clusters.sub {R : ℕ → ℝ} {P Q : ℝ → ℝ} (h : Clusters R P) (h' : Clusters R Q) :
    Clusters R (P - Q) := by
  intro u t
  obtain ⟨f, hf, ht, hz⟩ := h u t
  obtain ⟨g, hg, ht', hz'⟩ := h' u t
  refine ⟨f-g, hf.sub hg, fun x => (ht x).sub (ht' x), fun j k x hj ha hb => ?_⟩
  rw [iteratedDeriv_sub (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)),
    hz j k x hj ha hb, hz' j k x hj ha hb, sub_self]

def Zeros (f : ℝ → ℝ) (k N : ℕ) (D : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, (∀ i, i ≤ N → x i ∈ Icc 0 D) ∧
    (∀ i j, i ≤ j → j ≤ N → x i ≤ x j) ∧
    ∀ i j, i ≤ j → j ≤ N → x i = x j → iteratedDeriv (k + (j-i)) f (x i) = 0

variable {f : ℝ → ℝ} {k N : ℕ} {D : ℝ}

private lemma interlace (hf : ContDiff ℝ ∞ f) (h : Zeros f k (N+1) D) : Zeros f (k+1) N D := by
  obtain ⟨x, hx, hm, hz⟩ := h
  have hr (i : ℕ) (hi : i ≤ N) : ∃ y, x i ≤ y ∧ y ≤ x (i+1) ∧
      (x i = y → x i = x (i+1)) ∧ (y = x (i+1) → x i = x (i+1)) ∧
      iteratedDeriv (k+1) f y = 0 := by
    rcases (hm i (i+1) (by omega) (by omega)).eq_or_lt with he | hl
    · exact ⟨x i, le_rfl, he.le, fun _ => he, fun _ => he,
        by simpa using hz i (i+1) (by omega) (by omega) he⟩
    have he (j : ℕ) (hj : j ≤ N+1) : iteratedDeriv k f (x j) = 0 := by
      simpa using hz j j le_rfl hj rfl
    obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_zero hl
      (hf.continuous_iteratedDeriv k (by simp)).continuousOn
      ((he i (by omega)).trans (he (i+1) (by omega)).symm)
    exact ⟨y, hy.1.le, hy.2.le, fun he => (hy.1.ne he).elim, fun he => (hy.2.ne he).elim,
      by rwa [iteratedDeriv_succ]⟩
  choose! y hy using hr
  refine ⟨y, fun i hi => ⟨(hx i (by omega)).1.trans (hy i hi).1,
    (hy i hi).2.1.trans (hx (i+1) (by omega)).2⟩, ?_, ?_⟩
  · intro i j hij hj
    rcases hij.eq_or_lt with rfl | hl
    · exact le_rfl
    exact (hy i (by omega)).2.1.trans ((hm (i+1) j hl (by omega)).trans (hy j hj).1)
  intro i j hij hj he
  rcases hij.eq_or_lt with rfl | hl
  · simpa using (hy i hj).2.2.2.2
  obtain ⟨-, h₁, -, h₂, -⟩ := hy i (by omega)
  obtain ⟨h₃, -, h₄, -⟩ := hy j hj
  have h₅ := hm (i+1) j hl (by omega)
  have h₆ := h₁.antisymm (h₅.trans (h₃.trans he.ge))
  have h₇ := h₃.antisymm (he.ge.trans (h₁.trans h₅))
  have hi : x i = y i := (h₂ h₆).trans h₆.symm
  have hlast : x i = x (j+1) := hi.trans (he.trans (h₇.symm.trans (h₄ h₇)))
  rw [← hi, show k+1+(j-i) = k+(j+1-i) by omega]
  exact hz i _ (by omega) (by omega) hlast

theorem Zeros.iterate (hf : ContDiff ℝ ∞ f) (h : Zeros f 0 (N+k) D) : Zeros f k N D := by
  induction k generalizing N with
  | zero => exact h
  | succ k ih =>
    apply interlace hf
    exact ih (by rwa [show N+1+k = N+(k+1) by omega])

theorem Zeros.length (h : Zeros f k N D) {d : ℝ}
    (hs : ∀ x y z, x ≤ z → z ≤ y → y-x ≤ d → iteratedDeriv k f x = 0 →
      iteratedDeriv k f y = 0 → iteratedDeriv (k+1) f z = 0 → False)
    (hf : ContDiff ℝ ∞ f) : d * N ≤ D := by
  obtain ⟨x, hx, hm, hz⟩ := h
  have hr (j : ℕ) (hj : j ≤ N) : iteratedDeriv k f (x j) = 0 := by
    simpa using hz j j le_rfl hj rfl
  have h (i : ℕ) (hi : i+1 ≤ N) : d < x (i+1) - x i := by
    by_contra! hle
    have hn z := hs (x i) (x (i+1)) z
    rcases (hm i (i+1) (by omega) hi).eq_or_lt with he | hl
    · exact hn _ le_rfl he.le hle (hr i (by omega)) (hr _ hi) (by simpa using hz i _ (by omega) hi he)
    obtain ⟨z, h₁, h₂⟩ := exists_deriv_eq_zero hl
      (hf.continuous_iteratedDeriv k (by simp)).continuousOn
      ((hr i (by omega)).trans (hr _ hi).symm)
    exact hn z h₁.1.le h₁.2.le hle (hr i (by omega)) (hr _ hi) (by rwa [iteratedDeriv_succ])
  have hl (i : ℕ) (hi : i ≤ N) : d * i ≤ x i := by
    induction i with
    | zero => simpa using (hx 0 hi).1
    | succ i ih => push_cast; linarith [h i hi, ih (by omega)]
  exact (hl _ le_rfl).trans (hx N le_rfl).2

end TriangleTrace
