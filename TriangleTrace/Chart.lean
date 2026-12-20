module

public import TriangleTrace.Corner
public import TriangleTrace.Halves
public import TriangleTrace.Row

/-! Construct the corner decomposition on the same probability space for
every triangle. For a fixed column there is at most one point in each path
at which we use continuity instead of the derivative formula. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Real Set

namespace TriangleTrace.Angles

variable {a b c : ℝ} (h : Angles a b c)

private def cuts : Cuts := ⟨_, _, (h.pos_mem 0).1, h.pos_mono zero_lt_one, (h.pos_mem 1).2⟩

private lemma regular (j : Fin 6) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    h.point (h.cuts.path j r) ≠ 0 ∧ h.point (h.cuts.path j r) ≠ 1 :=
  h.gap_of_margin (h.cuts.inside j hr) (mul_pos (h.cuts.step_bound j).1 hr.1) (h.cuts.clear j hr)

private def F (i : Fin 6 × ℝ) (t : ℝ) :=
  if t ∈ Ioo (0 : ℝ) 1 then h.row (h.cuts.path i.1 i.2) t else 0

private def G (i : Fin 6 × ℝ) (t : ℝ) :=
  if t ∈ Ioo (0 : ℝ) 1 ∧ h.cuts.path i.1 i.2 ≠ t then
    h.rowDeriv (h.cuts.path i.1 i.2) t * h.cuts.step i.1 else 0

private lemma bounds : ∃ C, (∀ j t, ‖h.F (j, 1) t‖ ≤ C) ∧
    ∀ i : Fin 6 × ℝ, i.2 ∈ Ioo (0 : ℝ) 1 → ∀ t, ‖h.G i t‖ ≤ C / i.2 := by
  have hu : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  choose k hk using fun j => h.row_bounded (h.cuts.inside j hu)
    (h.regular j hu).1 (h.regular j hu).2
  obtain ⟨m, hm⟩ := (finite_range k).bddAbove
  let C := π ^ 2 + 34 / least a b c
  have hC : 0 < C := by have := h.least_pos; unfold C; positivity
  have h₀ : 0 ≤ max m C := le_max_of_le_right hC.le
  refine ⟨max m C, fun j t => ?_, fun i hi t => ?_⟩
  · unfold F
    split_ifs with ht
    · exact le_max_of_le_left ((hk j t ht).trans (hm (mem_range_self _)))
    rwa [norm_zero]
  unfold G
  split_ifs with ht
  · have h₁ := h.cuts.step_bound i.1 |>.1
    have hi' := Ioo_subset_Ioc_self hi
    have hb := h.row_bound (h.cuts.inside i.1 hi') ht.1 ht.2 (mul_pos h₁ hi.1)
      (h.cuts.clear i.1 hi')
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_right hb h₁.le).trans ?_
    rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ h₁.ne']
    exact div_le_div_of_nonneg_right (le_max_right ..) hi.1.le
  rw [norm_zero]
  exact div_nonneg h₀ hi.1.le

private lemma deriv (j : Fin 6) (t : ℝ) : ∃ z, ∀ r ∈ Ioo (0 : ℝ) 1, r ≠ z →
    HasDerivAt (fun x => h.F (j, x) t) (h.G (j, r) t) r := by
  refine ⟨h.cuts.radial j t, fun r hr hn => ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · have he : h.cuts.path j r ≠ t := by
      intro he
      apply hn
      rw [← he, Cuts.radial, Cuts.path, add_sub_cancel_left, mul_div_cancel_left₀ _
        (abs_pos.mp (h.cuts.step_bound j).1)]
    obtain ⟨hx, hx'⟩ := h.regular j (Ioo_subset_Ioc_self hr)
    simp only [F, G, ht, he, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact (h.row_deriv (h.cuts.inside j (Ioo_subset_Ioc_self hr)) ht he hx hx').comp r
      (h.cuts.path_deriv j r)
  simp only [F, G, ht, false_and, ↓reduceIte]
  exact hasDerivAt_const _ _

theorem chart : Nonempty (Rows ds h.diagonal h.compared) := by
  obtain ⟨C, ha, hg⟩ := h.bounds
  have hs : ∀ᵐ s ∂ds, s ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  refine ⟨{
    part := h.cuts.part
    dist := h.cuts.dist
    part_meas := h.cuts.part_meas
    dist_meas := h.cuts.dist_meas
    dist_mem := h.cuts.dist_mem
    size := h.cuts.size
    F := h.F
    G := h.G
    mF := Measurable.ite (measurable_snd measurableSet_Ioo)
      (h.row_meas.comp ((h.cuts.meas_path.comp measurable_fst).prodMk measurable_snd))
      measurable_const
    mG := Measurable.ite ((measurable_snd measurableSet_Ioo).inter
      (measurableSet_eq_fun (h.cuts.meas_path.comp measurable_fst) measurable_snd).compl)
      ((h.rowDeriv_meas.comp ((h.cuts.meas_path.comp measurable_fst).prodMk measurable_snd)).mul
        ((measurable_of_countable h.cuts.step).comp (measurable_fst.comp measurable_fst)))
      measurable_const
    cont := ?_
    deriv := h.deriv
    C := C
    anchor := ha
    growth := hg
    diag := ?_
    kernel := ?_
  }⟩
  · intro j t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [F, ite_eq_left ht]
      exact fun r hr => ((h.row_cont (h.cuts.inside j hr) ht (fun _ => h.regular j hr)).comp
        (h.cuts.path_deriv j r).continuousAt).continuousWithinAt
    simp only [F, ite_eq_right ht]
    exact continuousOn_const
  · filter_upwards [hs] with s hs
    simp only [F, ite_eq_left hs, Cuts.back, row_diag]
  · filter_upwards [quasiMeasurePreserving_fst.ae hs, quasiMeasurePreserving_snd.ae hs,
      off_diagonal] with p hs ht hn
    simp only [F, ite_eq_left ht, Cuts.back]
    exact h.row_kernel hs ht hn

end TriangleTrace.Angles
