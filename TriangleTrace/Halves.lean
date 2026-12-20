module

public import TriangleTrace.Margin

/-! Six affine paths in arclength, from the vertices to the midpoints.
The radial parameter is normalized separately on each half-side. -/

@[expose] public section
noncomputable section
open Filter Set Real MeasureTheory MeasureTheory.Measure

namespace TriangleTrace

structure Cuts where
  u : ℝ
  v : ℝ
  left : 0 < u
  middle : u < v
  right : v < 1

namespace Cuts

variable (p : Cuts)

def start : Fin 6 → ℝ := ![0, p.u, p.u, p.v, p.v, 1]

def step : Fin 6 → ℝ := ![p.u / 2, -(p.u / 2), (p.v - p.u) / 2, -((p.v - p.u) / 2),
  (1 - p.v) / 2, -((1 - p.v) / 2)]

def path (j : Fin 6) (r : ℝ) := p.start j + p.step j * r

def part (s : ℝ) : Fin 6 :=
  if s < p.u / 2 then 0 else if s < p.u then 1 else if s < (p.u + p.v) / 2 then 2
  else if s < p.v then 3 else if s < (1 + p.v) / 2 then 4 else 5

def radial (j : Fin 6) (s : ℝ) := (s - p.start j) / p.step j

def dist (s : ℝ) := p.radial (p.part s) s

lemma step_bound (j : Fin 6) : 0 < |p.step j| ∧ |p.step j| ≤ 1 / 2 := by
  fin_cases j <;> norm_num [step, abs_of_pos (half_pos p.left),
    abs_of_pos (half_pos (sub_pos.mpr p.middle)), abs_of_pos (half_pos (sub_pos.mpr p.right))] <;>
      constructor <;> linarith [p.left, p.middle, p.right]

lemma invert (j : Fin 6) (s : ℝ) : p.path j (p.radial j s) = s := by
  simp only [path, radial, mul_div_cancel₀ _ (abs_pos.mp (p.step_bound j).1)]
  ring

lemma back (s : ℝ) : p.path (p.part s) (p.dist s) = s := p.invert _ _

lemma part_meas : Measurable p.part := by
  unfold part
  repeat' first | exact measurable_const | apply Measurable.ite measurableSet_Iio

lemma dist_meas : Measurable p.dist :=
  (measurable_id.sub ((measurable_of_countable p.start).comp p.part_meas)).div
    ((measurable_of_countable p.step).comp p.part_meas)

lemma meas_path : Measurable (Function.uncurry p.path) :=
  ((measurable_of_countable p.start).comp measurable_fst).add
    (((measurable_of_countable p.step).comp measurable_fst).mul measurable_snd)

lemma path_deriv (j : Fin 6) (r : ℝ) : HasDerivAt (p.path j) (p.step j) r := by
  have hd := ((hasDerivAt_id' r).const_mul (p.step j)).const_add (p.start j)
  rw [mul_one] at hd
  exact hd

lemma clear (j : Fin 6) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    |p.step j| * r ≤ margin p.u p.v (p.path j r) := by
  have h₁ := p.left
  have h₂ := p.middle
  have h₃ := p.right
  have h₄ := mul_le_of_le_one_right (p.step_bound j).1.le hr.2
  have L (s d : ℝ) (ha : d ≤ s) (hb : d ≤ p.u - s) : d ≤ margin p.u p.v s := by
    simp only [margin, le_min_iff, abs_sub_comm s]
    exact ⟨⟨ha, by linarith⟩, hb.trans (le_abs_self _),
      le_trans (by linarith : d ≤ p.v - s) (le_abs_self _)⟩
  have M (s d : ℝ) (ha : d ≤ s - p.u) (hb : d ≤ p.v - s) : d ≤ margin p.u p.v s := by
    simp only [margin, le_min_iff, abs_sub_comm s p.v]
    exact ⟨⟨by linarith, by linarith⟩, ha.trans (le_abs_self _), hb.trans (le_abs_self _)⟩
  have R (s d : ℝ) (ha : d ≤ s - p.v) (hb : d ≤ 1 - s) : d ≤ margin p.u p.v s := by
    simp only [margin, le_min_iff]
    exact ⟨⟨by linarith, hb⟩, le_trans (by linarith : d ≤ s - p.u) (le_abs_self _),
      ha.trans (le_abs_self _)⟩
  fin_cases j <;> norm_num [path, start, step, abs_of_pos (half_pos h₁),
    abs_of_pos (half_pos (sub_pos.mpr h₂)), abs_of_pos (half_pos (sub_pos.mpr h₃))] at h₄ ⊢
  · apply L <;> linarith
  · apply L <;> linarith
  · apply M <;> linarith
  · apply M <;> linarith
  · apply R <;> linarith
  · apply R <;> linarith

lemma inside (j : Fin 6) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : p.path j r ∈ Ioo (0 : ℝ) 1 := by
  have h := (mul_pos (p.step_bound j).1 hr.1).trans_le (p.clear j hr)
  simp only [margin, lt_min_iff] at h
  exact ⟨h.1.1, sub_pos.mp h.1.2⟩

lemma dist_mem : ∀ᵐ s ∂ds, p.dist s ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [show ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo,
    ds.ae_ne (p.u / 2), ds.ae_ne p.u, ds.ae_ne ((p.u + p.v) / 2), ds.ae_ne p.v,
    ds.ae_ne ((1 + p.v) / 2)] with s hs h₁ h₂ h₃ h₄ h₅
  have f {x y : ℝ} (hx : 0 < x) (hy : x < y) : x / y ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hx (hx.trans hy), (div_lt_one (hx.trans hy)).mpr hy⟩
  have g {x y : ℝ} (hx : x < 0) (hy : y < x) : x / y ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos_of_neg_of_neg hx (hy.trans hx), (div_lt_one_of_neg (hy.trans hx)).mpr hy⟩
  have after {x : ℝ} (h : s ≠ x) (hl : ¬s < x) : x < s := (le_of_not_gt hl).lt_of_ne h.symm
  unfold dist radial part
  split_ifs with k₁ k₂ k₃ k₄ k₅ <;> norm_num [start, step]
  · exact f hs.1 k₁
  · apply g <;> linarith [after h₁ k₁]
  · apply f <;> linarith [after h₂ k₂]
  · apply g <;> linarith [after h₃ k₃]
  · apply f <;> linarith [after h₄ k₄]
  · apply g <;> linarith [after h₅ k₅, hs.2]

lemma size (j : Fin 6) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ds.real {s | p.part s = j ∧ p.dist s < r} ≤ r := by
  let I := Icc (p.start j - r / 2) (p.start j + r / 2)
  have he : {s | p.part s = j ∧ p.dist s < r} ≤ᵐ[ds] I := by
    filter_upwards [p.dist_mem] with s hs
    rintro ⟨hj, h⟩
    have he := p.back s
    rw [hj, path] at he
    have ht : |p.step j * p.dist s| ≤ 1 / 2 * r := by
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_mul (p.step_bound j).2 h.le hs.1.le (by norm_num)
    obtain ⟨h₁, h₂⟩ := abs_le.mp ht
    exact show s ∈ I from ⟨by linarith, by linarith⟩
  have h : ds {s | p.part s = j ∧ p.dist s < r} ≤ volume I :=
    (measure_mono_ae he).trans (restrict_le_self _)
  unfold I at h
  rw [Real.volume_Icc, show p.start j + r / 2 - (p.start j - r / 2) = r by ring] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hr.1.le)

end Cuts
end TriangleTrace
