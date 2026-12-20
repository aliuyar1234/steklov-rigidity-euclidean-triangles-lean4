module

public import TriangleTrace.Harmonics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Insert a factor `r^k` at frequency `k`. For `0 ≤ r < 1` the power
series is absolutely convergent. The adjoint is square summable, so we can
then let `r` approach one without assuming a formula for the inverse. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate Topology

namespace TriangleTrace

def chordPhase (g : ℝ → ℂ) (p : ℝ × ℝ) := g p.2 * conj (g p.1)

def abelKernel (g : ℝ → ℂ) (r : ℝ) (p : ℝ × ℝ) := -log ‖1 - (r : ℂ) * chordPhase g p‖

variable {g : ℝ → ℂ} {r : ℝ} {T : Harmonics →L[ℝ] BoundarySpace}

lemma phase_norm (hg : ∀ s, ‖g s‖ = 1) (p : ℝ × ℝ) : ‖chordPhase g p‖ = 1 := by
  rw [chordPhase, norm_mul, Complex.norm_conj, hg, hg, one_mul]

private lemma power_re (g : ℝ → ℂ) (r : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (((r : ℂ) * chordPhase g p) ^ (n + 1) / (n + 1 : ℂ)).re =
      r ^ (n + 1) * ⟪mode g n p.1, mode g n p.2⟫ := by
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_add, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mode, mode, real_inner_smul_right,
    real_inner_smul_left, Complex.inner, map_pow, ← mul_pow]
  unfold chordPhase
  rw [← mul_assoc (√((n : ℝ) + 1))⁻¹, ← sq, inv_pow, sq_sqrt (by positivity)]
  ring

private lemma expansion (hg : ∀ s, ‖g s‖ = 1) (hr : r ∈ Ico (0 : ℝ) 1) (p : ℝ × ℝ) :
    HasSum (fun n : ℕ => r ^ (n + 1) * ⟪mode g n p.1, mode g n p.2⟫) (abelKernel g r p) := by
  have h : ‖(r : ℂ) * chordPhase g p‖ < 1 := by
    rw [norm_mul, phase_norm hg, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact hr.2
  simpa only [power_re, Complex.neg_re, Complex.log_re, abelKernel] using
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' h))

theorem abel_series (ht : IsBoundaryTrace g T) (hm : Measurable g) (hg : ∀ s, ‖g s‖ = 1)
    (x : BoundarySpace) (hx : (∫ s, x s ∂ds) = 0) (hr : r ∈ Ico (0 : ℝ) 1) :
    Integrable (fun p => abelKernel g r p * x p.1 * x p.2) (ds.prod ds) ∧
    HasSum (fun n : ℕ => r ^ (n + 1) * ‖adjoint T x n‖ ^ 2) (quadratic (abelKernel g r) x) := by
  have := ds_probability
  let F (n : ℕ) (p : ℝ × ℝ) := r ^ (n + 1) * (⟪mode g n p.1, mode g n p.2⟫ * x p.1 * x p.2)
  let M (n : ℕ) (p : ℝ × ℝ) := r ^ (n + 1) * (‖x p.1‖ * ‖x p.2‖)
  let f (p : ℝ × ℝ) := abelKernel g r p * x p.1 * x p.2
  have hi (n : ℕ) : Integrable (F n) (ds.prod ds) :=
    (mode_integrable hm hg x n).const_mul _
  have hb (p : ℝ × ℝ) (n : ℕ) : ‖F n p‖ ≤ M n p := by
    unfold F M
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1 _)]
    exact mul_le_mul_of_nonneg_left (mode_bound hg x n p) (pow_nonneg hr.1 _)
  have hl (p : ℝ × ℝ) : HasSum (fun n => F n p) (f p) := by
    simpa only [F, f, mul_assoc] using (((expansion hg hr p).mul_right (x p.1)).mul_right (x p.2))
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_lt_one hr.1 hr.2)
  have hs' (p : ℝ × ℝ) := hs.mul_right (‖x p.1‖ * ‖x p.2‖)
  have hi' : Integrable (fun p => ∑' n, M n p) (ds.prod ds) := by
    simp_rw [M, fun p => (hs' p).tsum_eq]
    have h := (Lp.memLp x).integrable (by norm_num)
    exact (h.norm.mul_prod h.norm).const_mul _
  constructor
  · refine hi'.mono' ?_ (Eventually.of_forall fun p =>
      (hl p).norm_le_of_bounded (hs' p).summable.hasSum (hb p))
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun n =>
      (integrable_finsetSum (Finset.range n) (fun j _ => hi j)).aestronglyMeasurable)
      (Eventually.of_forall fun p => (hl p).tendsto_sum_nat)
  have e := hasSum_integral_of_dominated_convergence (F := F) (f := f) M
    (fun n => (hi n).aestronglyMeasurable) (fun n => Eventually.of_forall fun p => hb p n)
    (Eventually.of_forall fun p => (hs' p).summable) hi' (Eventually.of_forall hl)
  simpa only [F, f, quadratic, integral_const_mul, mode_integral ht hm hg x hx] using e

lemma eventually_radius : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ico (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with r hr h using ⟨(mem_Ioi.mp h).le, hr⟩

theorem abel_limit (ht : IsBoundaryTrace g T) (hm : Measurable g) (hg : ∀ s, ‖g s‖ = 1)
    (x : BoundarySpace) (hx : (∫ s, x s ∂ds) = 0) :
    Tendsto (fun r => quadratic (abelKernel g r) x) (𝓝[<] 1) (𝓝 ⟪x, gram T x⟫) := by
  have hs : HasSum (fun n : ℕ => ‖adjoint T x n‖ ^ 2) ⟪x, gram T x⟫ := by
    change HasSum _ ⟪x, T (adjoint T x)⟫
    rw [← adjoint_inner_left]
    simpa only [real_inner_self_eq_norm_sq] using
      (lp.hasSum_inner (𝕜 := ℝ) (adjoint T x) (adjoint T x))
  have hl : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
    (f := fun r n => r ^ (n + 1) * ‖adjoint T x n‖ ^ 2)
    (g := fun n => ‖adjoint T x n‖ ^ 2) hs.summable
    (fun n => by simpa using (hl.pow (n + 1)).mul_const (‖adjoint T x n‖ ^ 2))
    (eventually_radius.mono fun r hr n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.1 hr.2.le))
  rw [hs.tsum_eq] at h
  exact h.congr' (eventually_radius.mono fun _ hr => (abel_series ht hm hg x hx hr).2.tsum_eq)

end TriangleTrace
