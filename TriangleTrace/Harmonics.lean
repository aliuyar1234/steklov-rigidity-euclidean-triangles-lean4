module

public import TriangleTrace.Position
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The weak Steklov problem in harmonic coordinates, before inversion.
Use real Hilbert spaces. One complex coefficient encodes the cosine and sine
at each positive frequency. The squared energy norm is Dirichlet energy / π.
The trace is centered using ordinary arclength on the entire boundary. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real ContinuousLinearMap
open scoped RealInnerProductSpace lp

namespace TriangleTrace

abbrev Harmonics := ℓ²(ℕ, ℂ)
abbrev BoundarySpace := Lp ℝ 2 ds

/-- Composition of the normalized disk modes with the inverse boundary chart `g`. -/
def mode (g : ℝ → ℂ) (n : ℕ) (s : ℝ) := (√((n : ℝ) + 1))⁻¹ • g s ^ (n + 1)

/-- The bounded trace operator is specified on a dense span. -/
def IsBoundaryTrace (g : ℝ → ℂ) (T : Harmonics →L[ℝ] BoundarySpace) : Prop :=
  ∀ n (z : ℂ), ∀ᵐ s ∂ds, T (lp.single 2 n z) s =
    ⟪z, mode g n s⟫ - ∫ t, ⟪z, mode g n t⟫ ∂ds

/-- An ordered complete basis of boundary traces of weak eigenfunctions, with
the constants split off. `L` is the original perimeter, `ds` is arclength
divided by `L`. The test vector `v` runs over the full harmonic energy space. -/
def SteklovSpectrum (g : ℝ → ℂ) (L : ℝ) (σ : ℕ → ℝ) : Prop :=
  σ 0 = 0 ∧ 0 < σ 1 ∧ Monotone σ ∧
  ∃ (T : Harmonics →L[ℝ] BoundarySpace) (e : HilbertBasis ℕ ℝ BoundarySpace),
    IsBoundaryTrace g T ∧ (∀ᵐ s ∂ds, e 0 s = 1) ∧ ∀ j : ℕ, ∃ u : Harmonics,
      T u = e (j + 1) ∧ ∀ v, π * ⟪u, v⟫ = L * σ (j + 1) * ⟪e (j + 1), T v⟫

def inverted (L : ℝ) (σ : ℕ → ℝ) (j : ℕ) := π / (L * σ (j + 1))

def gram (T : Harmonics →L[ℝ] BoundarySpace) : BoundarySpace →ₗ[ℝ] BoundarySpace :=
  (T.comp (adjoint T)).toLinearMap

variable {T : Harmonics →L[ℝ] BoundarySpace} {g : ℝ → ℂ} {σ : ℕ → ℝ} {L : ℝ}

lemma gram_symmetric (T : Harmonics →L[ℝ] BoundarySpace) : (gram T).IsSymmetric := by
  intro x y
  change ⟪T (adjoint T x), y⟫ = ⟪x, T (adjoint T y)⟫
  rw [← adjoint_inner_right, adjoint_inner_left]

theorem SteklovSpectrum.invert (hs : SteklovSpectrum g L σ) (hL : 0 < L) :
    ∃ (T : Harmonics →L[ℝ] BoundarySpace) (e : HilbertBasis ℕ ℝ BoundarySpace),
      IsBoundaryTrace g T ∧ (∀ᵐ s ∂ds, e 0 s = 1) ∧
      (∀ j, gram T (e (j + 1)) = inverted L σ j • e (j + 1)) ∧ Antitone (inverted L σ) := by
  obtain ⟨_, hp, hm, T, e, ht, he, hw⟩ := hs
  have hpos (j : ℕ) : 0 < L * σ (j + 1) := mul_pos hL (hp.trans_le (hm (by omega)))
  refine ⟨T, e, ht, he, fun j => ?_, fun i j h => div_le_div_of_nonneg_left pi_pos.le
    (hpos i) (mul_le_mul_of_nonneg_left (hm (Nat.succ_le_succ h)) hL.le)⟩
  obtain ⟨u, hu, hu'⟩ := hw j
  have h : adjoint T (e (j + 1)) = inverted L σ j • u := by
    apply ext_inner_right ℝ
    intro v
    rw [adjoint_inner_left, real_inner_smul_left, inverted, div_mul_eq_mul_div,
      eq_div_iff (hpos j).ne', hu', mul_comm]
  change T (adjoint T (e (j + 1))) = _
  rw [h, map_smul, hu]

lemma mode_norm {s : ℝ} (hg : ‖g s‖ = 1) (n : ℕ) : ‖mode g n s‖ ≤ 1 := by
  rw [mode, norm_smul, norm_pow, hg, one_pow, mul_one, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by simp))

lemma mode_meas (hg : Measurable g) (n : ℕ) : Measurable (mode g n) := by
  unfold mode
  fun_prop

private lemma trace_coeff (ht : IsBoundaryTrace g T) (x : BoundarySpace)
    (hx : (∫ s, x s ∂ds) = 0) (n : ℕ) (z : ℂ) :
    (∫ s, ⟪z, mode g n s⟫ * x s ∂ds) = ⟪z, adjoint T x n⟫ := by
  have := ds_probability
  let c := ∫ t, ⟪z, mode g n t⟫ ∂ds
  have he : (fun s => ⟪z, mode g n s⟫ * x s) =ᵐ[ds]
      fun s => T (lp.single 2 n z) s * x s + c * x s := by
    filter_upwards [ht n z] with s hs
    rw [hs]; unfold c; ring
  have hi : Integrable (fun s => T (lp.single 2 n z) s * x s) ds :=
    (Lp.memLp (T (lp.single 2 n z))).integrable_mul (Lp.memLp x)
  rw [integral_congr_ae he, integral_add hi
    (((Lp.memLp x).integrable (by norm_num)).const_mul _), integral_const_mul, hx, mul_zero,
    add_zero, ← lp.inner_single_left n z (adjoint T x), adjoint_inner_right, L2.inner_def]
  simp only [Real.inner_apply]

lemma mode_bound (hg : ∀ s, ‖g s‖ = 1) (x : BoundarySpace) (n : ℕ) (p : ℝ × ℝ) :
    ‖⟪mode g n p.1, mode g n p.2⟫ * x p.1 * x p.2‖ ≤ ‖x p.1‖ * ‖x p.2‖ := by
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (mode_norm (hg _) n)).trans (mode_norm (hg _) n)))

lemma mode_integrable (hm : Measurable g) (hg : ∀ s, ‖g s‖ = 1) (x : BoundarySpace) (n : ℕ) :
    Integrable (fun p : ℝ × ℝ => ⟪mode g n p.1, mode g n p.2⟫ * x p.1 * x p.2) (ds.prod ds) := by
  have := ds_probability
  have hi := (Lp.memLp x).integrable (by norm_num)
  have hx' := (Lp.stronglyMeasurable x).measurable
  have h := mode_meas hm n
  refine (hi.norm.mul_prod hi.norm).mono' ?_ (Eventually.of_forall (mode_bound hg x n))
  exact ((((continuous_inner (𝕜 := ℝ)).measurable.comp
    ((h.comp measurable_fst).prodMk (h.comp measurable_snd))).mul
    (hx'.comp measurable_fst)).mul (hx'.comp measurable_snd)).aestronglyMeasurable

/-- The double integral of one pair of modes gives a single squared coefficient
of the adjoint. No assumption on the integral kernel of the inverse is used. -/
lemma mode_integral (ht : IsBoundaryTrace g T) (hm : Measurable g) (hg : ∀ s, ‖g s‖ = 1)
    (x : BoundarySpace) (hx : (∫ s, x s ∂ds) = 0) (n : ℕ) :
    (∫ p, ⟪mode g n p.1, mode g n p.2⟫ * x p.1 * x p.2 ∂ds.prod ds) =
      ‖adjoint T x n‖ ^ 2 := by
  have := ds_probability
  rw [integral_prod _ (mode_integrable hm hg x n), ← real_inner_self_eq_norm_sq,
    ← trace_coeff ht x hx]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [mul_right_comm _ (x s), integral_mul_const, trace_coeff ht x hx, real_inner_comm
    (mode g n s) (adjoint T x n)]

end TriangleTrace
