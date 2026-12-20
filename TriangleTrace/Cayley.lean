module

public import TriangleTrace.Kernel
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-! Work in upper half-plane coordinates. The measure is the pullback of unit
arclength and `θ` is the disk comparison angle, uniform modulo `2π`. -/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Real
open Complex (I)

namespace TriangleTrace

def cayley (x : ℝ) : ℂ := (x - I) / (x + I)

private lemma denom (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

lemma cayley_deriv (x : ℝ) : deriv cayley x = 2 * I / (x + I) ^ 2 := by
  have h := (hasDerivAt_id' x).ofReal_comp
  have d := (h.sub_const I).div (h.add_const I) (denom x)
  convert! d.deriv using 1
  rw [Complex.ofReal_one]
  ring

private lemma speed_ne (x : ℝ) : ‖deriv cayley x‖ ≠ 0 := by
  rw [cayley_deriv, norm_ne_zero_iff]
  exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero _ (denom x))

theorem cayley_chord (x y : ℝ) :
    ‖cayley x - cayley y‖ = |x - y| * √(‖deriv cayley x‖ * ‖deriv cayley y‖) := by
  have h : (cayley x - cayley y) ^ 2 = ((x - y : ℝ) : ℂ) ^ 2 *
      (deriv cayley x * deriv cayley y) := by
    rw [cayley, cayley, Complex.ofReal_sub, cayley_deriv, cayley_deriv]
    have hx := denom x
    have hy := denom y
    field_simp
    ring
  have hn := congrArg norm h
  rw [norm_pow, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [← Real.sqrt_sq (norm_nonneg (cayley x - cayley y)), hn,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

lemma cayley_norm (x : ℝ) : ‖cayley x‖ = 1 := by
  have h : (x : ℂ) - I = starRingEnd ℂ ((x : ℂ) + I) := by
    rw [map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  rw [cayley, norm_div, h, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (denom _))]

lemma cayley_dist_pos {x y : ℝ} (h : x ≠ y) : 0 < ‖cayley x - cayley y‖ := by
  rw [cayley_chord]
  exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (Real.sqrt_pos.mpr (mul_pos
    (lt_of_le_of_ne' (norm_nonneg _) (speed_ne x)) (lt_of_le_of_ne' (norm_nonneg _) (speed_ne y))))

def uniformAngle : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))

def diskChord (θ : ℝ → ℝ) (p : ℝ × ℝ) :=
  log ‖circleMap 0 1 (θ p.2) - circleMap 0 1 (θ p.1)‖

/-- The comparison kernel pulled back to the real axis. Values on a product-null set
need not agree with `logDiagonal`; we compute the latter independently. -/
def difference (θ : ℝ → ℝ) (p : ℝ × ℝ) := diskChord θ p - log ‖cayley p.1 - cayley p.2‖

def logDiagonal (w : ℝ → ℝ) (x : ℝ) := log (2 * π) - log (‖deriv cayley x‖ / w x)

def lineKernel (w : ℝ → ℝ) (p : ℝ × ℝ) := log (|p.1 - p.2| * √(w p.1 * w p.2))

variable {μ : Measure ℝ} {θ w : ℝ → ℝ}

private lemma chord_slice (h : MeasurePreserving θ μ uniformAngle) (x : ℝ) :
    Integrable (fun y => diskChord θ (x, y)) μ ∧ (∫ y, diskChord θ (x, y) ∂μ) = 0 := by
  let a := circleMap 0 1 (θ x)
  let f (u : ℝ) := log ‖circleMap 0 1 u - a‖
  have ha : ‖a‖ = 1 := by simp [a, norm_circleMap_zero]
  have hp : 0 ≤ 2 * π := by positivity
  have hi : CircleIntegrable (fun z => log ‖z - a‖) 0 1 := by fun_prop
  have hm : Integrable f uniformAngle :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp hi).smul_measure (by finiteness)
  refine ⟨(h.integrable_comp hm.aestronglyMeasurable).mpr hm, ?_⟩
  have he := circleAverage_log_norm_sub_const₁ ha
  rw [circleAverage_def, intervalIntegral.integral_of_le hp] at he
  change (∫ y, f (θ y) ∂μ) = 0
  rw [← integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hm.aestronglyMeasurable),
    h.map_eq, uniformAngle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  exact he

variable [IsProbabilityMeasure μ]

theorem disk_mean (h : MeasurePreserving θ μ uniformAngle) :
    Integrable (diskChord θ) (μ.prod μ) ∧ (∫ p, diskChord θ p ∂μ.prod μ) = 0 := by
  have hm : Measurable (diskChord θ) := by
    have hm := (measurable_circleMap 0 1).comp h.measurable
    exact measurable_log.comp ((hm.comp measurable_snd).sub (hm.comp measurable_fst)).norm
  have h₁ (x : ℝ) := (chord_slice h x).1
  have h₂ (x : ℝ) := (chord_slice h x).2
  have hi : Integrable (diskChord θ) (μ.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall h₁,
      (integrable_const (4 : ℝ)).mono'
        hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hi : Integrable (fun y => 4 - diskChord θ (x, y)) μ := (integrable_const _).sub (h₁ x)
    refine (integral_mono (h₁ x).norm hi ?_).trans_eq ?_
    · intro y
      have hu : diskChord θ (x, y) ≤ 2 := by
        unfold diskChord
        refine (Real.log_le_self (norm_nonneg _)).trans ((norm_sub_le _ _).trans ?_)
        norm_num [norm_circleMap_zero]
      change ‖diskChord θ (x, y)‖ ≤ 4 - diskChord θ (x, y)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [integral_sub (integrable_const _) (h₁ x), h₂, integral_const, probReal_univ,
        one_smul, sub_zero]
  exact ⟨hi, by rw [integral_prod _ hi]; simp_rw [h₂]; exact integral_zero _ _⟩

variable [NullSingletonClass μ]

omit [IsProbabilityMeasure μ] in
lemma off_diagonal [SFinite μ] : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  refine (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    (Eventually.of_forall fun x => ?_)
  change ∀ᵐ y ∂μ, x ≠ y
  simp [ae_iff]

private lemma cancel_speed {x y : ℝ} (hx : 0 < w x) (hy : 0 < w y) (hne : x ≠ y) :
    lineKernel w (x, y) = (logDiagonal w x + logDiagonal w y) / 2 - log (2 * π) -
      difference θ (x, y) + diskChord θ (x, y) := by
  have hxy := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hp := mul_pos (lt_of_le_of_ne' (norm_nonneg _) (speed_ne x))
    (lt_of_le_of_ne' (norm_nonneg _) (speed_ne y))
  simp only [lineKernel, logDiagonal, difference, cayley_chord]
  rw [log_div (speed_ne x) hx.ne', log_div (speed_ne y) hy.ne',
    log_mul hxy.ne' (Real.sqrt_pos.mpr (mul_pos hx hy)).ne',
    log_mul hxy.ne' (Real.sqrt_pos.mpr hp).ne', log_sqrt hp.le,
    log_sqrt (mul_pos hx hy).le, log_mul hx.ne' hy.ne', log_mul (speed_ne x) (speed_ne y)]
  ring

/-- The integrated diagonal minus the double average is the line energy, with
the constant for a disk of perimeter one. No separate log-speed integrals occur. -/
theorem line_energy (h : MeasurePreserving θ μ uniformAngle) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hd : Integrable (logDiagonal w) μ) (hk : Integrable (difference θ) (μ.prod μ)) :
    Integrable (lineKernel w) (μ.prod μ) ∧
    (∫ x, logDiagonal w x ∂μ) - (∫ p, difference θ p ∂μ.prod μ) =
      log (2 * π) + ∫ p, lineKernel w p ∂μ.prod μ := by
  have he : lineKernel w =ᵐ[μ.prod μ] fun p =>
      (logDiagonal w p.1 + logDiagonal w p.2) / 2 - log (2 * π) - difference θ p + diskChord θ p := by
    filter_upwards [quasiMeasurePreserving_fst.ae hw, quasiMeasurePreserving_snd.ae hw,
      off_diagonal] with p hx hy hxy using cancel_speed hx hy hxy
  let m (p : ℝ × ℝ) := (logDiagonal w p.1 + logDiagonal w p.2) / 2
  have hi : Integrable m (μ.prod μ) := ((hd.comp_fst μ).add (hd.comp_snd μ)).div_const 2
  have hj : Integrable (fun p => m p - log (2 * π)) (μ.prod μ) := hi.sub (integrable_const _)
  have hl : Integrable (fun p => m p - log (2 * π) - difference θ p) (μ.prod μ) := hj.sub hk
  obtain ⟨hq, hz⟩ := disk_mean h
  refine ⟨(hl.add hq).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hl hq, hz,
    integral_sub hj hk, integral_sub hi (integrable_const _), integral_const]
  unfold m
  rw [integral_div, integral_add (hd.comp_fst μ) (hd.comp_snd μ),
    integral_fun_fst, integral_fun_snd]
  simp only [probReal_univ, one_smul]
  ring

end TriangleTrace
