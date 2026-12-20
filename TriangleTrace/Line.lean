module

public import TriangleTrace.Cayley
public import TriangleTrace.Evaluation
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The three sides in the real chart. Measures on individual intervals are
restrictions, not normalized; `sideMean` divides by both masses. -/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set

namespace TriangleTrace

def logScale (a b c : ℝ) := log (π / (sineSum a b c * Gamma a * Gamma b * Gamma c))

def logFactors (a b x : ℝ) := (a - 1) * log |x| + (b - 1) * log |1 - x|

/-- The two finite prevertices are null sets. We give the weight positive
finite values there, using the convention `Real.log 0 = 0`. -/
def scWeight (a b c x : ℝ) := exp (logScale a b c + logFactors a b x)

abbrev arclength (a b c : ℝ) :=
  (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (scWeight a b c x))

abbrev onA (μ : Measure ℝ) := μ.restrict (Ioi 1)
abbrev onB (μ : Measure ℝ) := μ.restrict (Iio 0)
abbrev onC (μ : Measure ℝ) := μ.restrict (Ioo 0 1)

structure Masses (a b c : ℝ) (μ : Measure ℝ) : Prop where
  ma : (onA μ).real univ = side a b c
  mb : (onB μ).real univ = side b a c
  mc : (onC μ).real univ = side c a b

def block (w : ℝ → ℝ) (μ ν : Measure ℝ) := ∫ p, lineKernel w p ∂μ.prod ν

def sideMean (w : ℝ → ℝ) (μ ν : Measure ℝ) := block w μ ν / (μ.real univ * ν.real univ)

variable {a b c : ℝ} {μ ν : Measure ℝ} {w : ℝ → ℝ}

lemma prod_mass (μ ν : Measure ℝ) [SFinite ν] :
    (μ.prod ν).real univ = μ.real univ * ν.real univ := by
  rw [← univ_prod_univ, measureReal_prod_prod]

lemma mean_mul (w : ℝ → ℝ) (hμ : 0 < μ.real univ) (hν : 0 < ν.real univ) :
    μ.real univ * ν.real univ * sideMean w μ ν = block w μ ν :=
  mul_div_cancel₀ _ (mul_pos hμ hν).ne'

lemma Masses.pos (m : Masses a b c μ) (h : Angles a b c) :
    0 < (onA μ).real univ ∧ 0 < (onB μ).real univ ∧ 0 < (onC μ).real univ := by
  rw [m.ma, m.mb, m.mc]
  exact ⟨div_pos (sin_angle_pos h.first) h.sum_pos,
    div_pos (sin_angle_pos h.swap.first) h.swap.sum_pos,
    div_pos (sin_angle_pos h.flip.swap.first) h.flip.swap.sum_pos⟩

lemma side_partition (μ : Measure ℝ) [NullSingletonClass μ] : μ = onA μ + (onB μ + onC μ) := by
  rw [onA, onB, onC, restrict_congr_set Iio_ae_eq_Iic, restrict_congr_set Ioo_ae_eq_Ioc,
    ← restrict_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    Iic_union_Ioc_eq_Iic zero_le_one, add_comm, ← restrict_union (Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi, Iic_union_Ioi, restrict_univ]

lemma block_symm (w : ℝ → ℝ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    block w μ ν = block w ν μ := by
  rw [block, block, ← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [lineKernel, Prod.fst_swap, Prod.snd_swap, abs_sub_comm p.2, mul_comm (w p.2)]

lemma mean_symm (w : ℝ → ℝ) (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    sideMean w μ ν = sideMean w ν μ := by
  rw [sideMean, sideMean, block_symm, mul_comm]

variable [IsFiniteMeasure μ] [NullSingletonClass μ]

private lemma blocks [SFinite ν] (hk : Integrable (lineKernel w) (μ.prod ν)) :
    block w μ ν = block w (onA μ) ν + (block w (onB μ) ν + block w (onC μ) ν) := by
  have he : μ.prod ν = (onA μ).prod ν + ((onB μ).prod ν + (onC μ).prod ν) := by
    rw [← add_prod, ← add_prod, ← side_partition]
  rw [he, integrable_add_measure, integrable_add_measure] at hk
  rw [block, he, integral_add_measure hk.1 (integrable_add_measure.mpr hk.2),
    integral_add_measure hk.2.1 hk.2.2]
  rfl

theorem partition_energy (h : Angles a b c) (m : Masses a b c μ)
    (hk : Integrable (lineKernel w) (μ.prod μ)) :
    (∫ p, lineKernel w p ∂μ.prod μ) = weighted (side a b c) (side b a c) (side c a b)
      (sideMean w (onA μ) (onA μ)) (sideMean w (onB μ) (onB μ)) (sideMean w (onC μ) (onC μ))
      (sideMean w (onA μ) (onB μ)) (sideMean w (onB μ) (onC μ)) (sideMean w (onC μ) (onA μ)) := by
  obtain ⟨ha, hb, hc⟩ := m.pos h
  have part (s : Set ℝ) : block w (μ.restrict s) μ = block w (onA μ) (μ.restrict s) +
      (block w (onB μ) (μ.restrict s) + block w (onC μ) (μ.restrict s)) :=
    (block_symm ..).trans (blocks (hk.mono_measure (prod_mono le_rfl restrict_le_self)))
  change block w μ μ = _
  rw [blocks hk, part, part, part, weighted, ← m.ma, ← m.mb, ← m.mc,
    sq, sq, sq, mean_mul _ ha ha, mean_mul _ hb hb, mean_mul _ hc hc,
    mean_mul _ ha hb, mean_mul _ hb hc, mean_mul _ hc ha, block_symm w (onB μ) (onA μ),
    block_symm w (onC μ) (onB μ), block_symm w (onA μ) (onC μ)]
  ring

end TriangleTrace
