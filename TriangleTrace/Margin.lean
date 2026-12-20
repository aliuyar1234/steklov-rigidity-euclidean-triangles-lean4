module

public import TriangleTrace.Position

/-! Control the arclength distance to a vertex directly in the real chart.
The comparison primitives are low-degree multiples of the density. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology

namespace TriangleTrace

def margin (u v s : ℝ) := min (min s (1 - s)) (min |s - u| |s - v|)
def gap (x : ℝ) := min |x| |x - 1|
def least (a b c : ℝ) := min a (min b c)

variable {a b c x : ℝ}

lemma Angles.least_pos (h : Angles a b c) : 0 < least a b c :=
  lt_min h.ha (lt_min h.hb h.hc)

lemma gap_pos (hx : x ≠ 0) (hx' : x ≠ 1) : 0 < gap x :=
  lt_min (abs_pos.mpr hx) (abs_pos.mpr (sub_ne_zero.mpr hx'))

namespace Angles

variable (h : Angles a b c) {D : Set ℝ} {k l : ℝ} {g : ℝ → ℝ} {L : Filter ℝ}
include h

private lemma increases (hc : Convex ℝ D)
    (hd : ∀ t ∈ D, t ≠ 0 ∧ t ≠ 1 ∧ ∃ v, HasDerivAt g v t ∧ k ≤ v + g t * rate a b t) :
    MonotoneOn (fun t => g t * scWeight a b c t - k * position a b c t) D := by
  have he (t : ℝ) (ht : t ∈ D) : ∃ v, HasDerivAt
      (fun u => g u * scWeight a b c u - k * position a b c u) v t ∧ 0 ≤ v := by
    obtain ⟨ht₀, ht₁, v, hv, hk⟩ := hd t ht
    refine ⟨_, (hv.fun_mul (weight_deriv _ _ _ ht₀ ht₁)).sub ((h.pos_deriv ht₀ ht₁).const_mul k), ?_⟩
    linear_combination mul_le_mul_of_nonneg_right hk (weight_pos a b c t).le
  refine monotoneOn_of_deriv_nonneg hc (fun t ht => (he t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
  intro t ht
  obtain ⟨v, hv, hp⟩ := he t (interior_subset ht)
  rwa [hv.deriv]

private lemma from_left [L.NeBot] (hc : Convex ℝ D) (hx : x ∈ D)
    (hf : Tendsto (position a b c) L (𝓝 l)) (hs : ∀ᶠ y in L, y ∈ D ∧ y ≤ x)
    (hg : ∀ t ∈ D, 0 ≤ g t)
    (hd : ∀ t ∈ D, t ≠ 0 ∧ t ≠ 1 ∧ ∃ v, HasDerivAt g v t ∧ k ≤ v + g t * rate a b t) :
    k * (position a b c x - l) ≤ g x * scWeight a b c x := by
  apply le_of_tendsto ((hf.const_sub _).const_mul k)
  filter_upwards [hs] with y hy
  linarith [h.increases hc hd hy.1 hx hy.2, mul_nonneg (hg y hy.1) (weight_pos a b c y).le]

private lemma from_right [L.NeBot] (hc : Convex ℝ D) (hx : x ∈ D)
    (hf : Tendsto (position a b c) L (𝓝 l)) (hs : ∀ᶠ y in L, y ∈ D ∧ x ≤ y)
    (hg : ∀ t ∈ D, g t ≤ 0)
    (hd : ∀ t ∈ D, t ≠ 0 ∧ t ≠ 1 ∧ ∃ v, HasDerivAt g v t ∧ k ≤ v + g t * rate a b t) :
    k * (l - position a b c x) ≤ -g x * scWeight a b c x := by
  apply le_of_tendsto ((hf.sub_const _).const_mul k)
  filter_upwards [hs] with y hy
  linarith [h.increases hc hd hx hy.1 hy.2,
    mul_nonpos_of_nonpos_of_nonneg (hg y hy.1) (weight_pos a b c y).le]

private lemma left_tail (hx : x < 0) : c * position a b c x ≤ (1 - x) * scWeight a b c x := by
  have he := h.from_left (k := c) (g := fun t => 1 - t) (convex_Iio 0) hx (pos_bot a b c)
    ((eventually_le_atBot x).mono fun _ hy => ⟨hy.trans_lt hx, hy⟩)
    (fun _ ht => sub_nonneg.mpr (le_trans (le_of_lt ht) zero_le_one))
  rw [← sub_zero (position a b c x)]
  apply he
  intro t ht
  have h₀ := (mem_Iio.mp ht).ne
  have h₁ := (lt_trans ht zero_lt_one).ne
  refine ⟨h₀, h₁, _, (hasDerivAt_id' t).const_sub 1, ?_⟩
  have hi : 0 ≤ (a - 1) / t := div_nonneg_of_nonpos (by linarith [h.first.2]) (le_of_lt ht)
  refine le_trans (le_add_of_nonneg_right hi : c ≤ _) (le_of_eq ?_)
  rw [rate]
  field_simp
  linear_combination t * (t - 1) * h.sum

private lemma left_vertex (hx : x < 0) : a * (position a b c 0 - position a b c x) ≤
    -(x * (1 - x)) * scWeight a b c x := by
  apply h.from_right (g := fun t => t * (1 - t)) (convex_Iio 0) hx
    (h.pos_cont.continuousAt.continuousWithinAt (s := Iio 0) (x := 0))
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx)).mono fun _ hy => ⟨hy.2, hy.1.le⟩)
    (fun _ ht => mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht)
      (sub_nonneg.mpr (le_trans (le_of_lt ht) zero_le_one)))
  intro t ht
  have h₀ := (mem_Iio.mp ht).ne
  have h₁ := (lt_trans ht zero_lt_one).ne
  refine ⟨h₀, h₁, _, (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).const_sub 1), ?_⟩
  have hi := mul_nonpos_of_nonneg_of_nonpos (add_pos h.ha h.hb).le (le_of_lt ht)
  refine le_trans (show a ≤ a - (a + b) * t by linarith) (le_of_eq ?_)
  rw [rate]; field_simp; ring

private lemma middle_left (hx : x ∈ Ioo (0 : ℝ) 1) :
    a * (position a b c x - position a b c 0) ≤ x * scWeight a b c x := by
  apply h.from_left (g := fun t => t) (convex_Ioo 0 1) hx
    (h.pos_cont.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0))
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.1)).mono fun _ hy =>
      ⟨⟨hy.1, hy.2.trans hx.2⟩, hy.2.le⟩) (fun _ ht => ht.1.le)
  intro t ht
  refine ⟨ht.1.ne', ht.2.ne, _, hasDerivAt_id' t, ?_⟩
  rw [rate, mul_add, mul_div_cancel₀ _ ht.1.ne']
  linarith [mul_nonneg ht.1.le (div_nonneg_of_nonpos (sub_nonpos.mpr h.swap.first.2.le)
    (sub_nonpos.mpr ht.2.le))]

private lemma middle_right (hx : x ∈ Ioo (0 : ℝ) 1) :
    b * (position a b c 1 - position a b c x) ≤ -(x - 1) * scWeight a b c x := by
  apply h.from_right (g := fun t => t - 1) (convex_Ioo 0 1) hx
    (h.pos_cont.continuousAt.continuousWithinAt (s := Iio 1) (x := 1))
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.2)).mono fun _ hy =>
      ⟨⟨hx.1.trans hy.1, hy.2⟩, hy.1.le⟩) (fun _ ht => sub_nonpos.mpr ht.2.le)
  intro t ht
  refine ⟨ht.1.ne', ht.2.ne, _, (hasDerivAt_id' t).sub_const 1, ?_⟩
  rw [rate, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr ht.2.ne)]
  linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.first.2.le) ht.1.le)]

private lemma right_vertex (hx : 1 < x) : b * (position a b c x - position a b c 1) ≤
    x * (x - 1) * scWeight a b c x := by
  apply h.from_left (g := fun t => t * (t - 1)) (convex_Ioi 1) hx
    (h.pos_cont.continuousAt.continuousWithinAt (s := Ioi 1) (x := 1))
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx)).mono fun _ hy => ⟨hy.1, hy.2.le⟩)
    (fun _ ht => mul_nonneg (zero_lt_one.trans ht).le (sub_pos.mpr ht).le)
  intro t ht
  have h₀ := (zero_lt_one.trans ht).ne'
  have h₁ := (mem_Ioi.mp ht).ne'
  refine ⟨h₀, h₁, _, (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).sub_const 1), ?_⟩
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (add_pos h.ha h.hb).le
    (sub_pos.mpr ht).le) : b ≤ _) (le_of_eq ?_)
  rw [rate]; field_simp; ring

private lemma right_tail (hx : 1 < x) : c * (1 - position a b c x) ≤ x * scWeight a b c x := by
  suffices c * (1 - position a b c x) ≤ -(-x) * scWeight a b c x by simpa using this
  apply h.from_right (g := fun t => -t) (convex_Ioi 1) hx h.pos_top
    ((eventually_ge_atTop x).mono fun _ hy => ⟨hx.trans_le hy, hy⟩)
    (fun _ ht => neg_nonpos.mpr (zero_lt_one.trans ht).le)
  intro t ht
  have h₀ := (zero_lt_one.trans ht).ne'
  have h₁ := (mem_Ioi.mp ht).ne'
  refine ⟨h₀, h₁, _, (hasDerivAt_id' t).neg, ?_⟩
  refine le_trans (le_add_of_nonneg_right (div_nonneg (sub_pos.mpr h.swap.first.2).le
    (sub_pos.mpr ht).le) : c ≤ _) (le_of_eq ?_)
  rw [rate]; field_simp
  linear_combination (t - 1) * h.sum

/-- `r` may be any lower bound on the four distances in arclength. -/
lemma margin_bound (hx : x ≠ 0) (hx' : x ≠ 1) {r : ℝ} (hr : 0 < r)
    (hm : r ≤ margin (position a b c 0) (position a b c 1) (position a b c x)) :
    least a b c * r ≤ 2 * gap x * scWeight a b c x := by
  simp only [margin, le_min_iff] at hm
  obtain ⟨⟨hl, hu⟩, h₀, h₁⟩ := hm
  have hw := (weight_pos a b c x).le
  have ha : least a b c ≤ a := min_le_left ..
  have hb : least a b c ≤ b := le_trans (min_le_right ..) (min_le_left ..)
  have hc : least a b c ≤ c := le_trans (min_le_right ..) (min_le_right ..)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [gap, abs_of_neg hneg, abs_of_neg (by linarith : x - 1 < 0), min_eq_left (by linarith)]
    rcases le_total x (-1) with he | he
    · exact ((mul_le_mul hc hl hr.le h.hc.le).trans (h.left_tail hneg)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hw)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (h.pos_mono hneg))] at h₀
    exact ((mul_le_mul ha h₀ hr.le h.ha.le).trans (h.left_vertex hneg)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hw)
  rcases lt_or_gt_of_ne hx' with hl' | hg
  · rw [gap, abs_of_pos hpos, abs_of_neg (sub_neg.mpr hl')]
    rw [abs_of_pos (sub_pos.mpr (h.pos_mono hpos))] at h₀
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (h.pos_mono hl'))] at h₁
    rcases le_total x (-(x - 1)) with he | he
    · rw [min_eq_left he]
      exact ((mul_le_mul ha h₀ hr.le h.ha.le).trans (h.middle_left ⟨hpos, hl'⟩)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hw)
    rw [min_eq_right he]
    exact ((mul_le_mul hb h₁ hr.le h.hb.le).trans (h.middle_right ⟨hpos, hl'⟩)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hw)
  rw [gap, abs_of_pos hpos, abs_of_pos (sub_pos.mpr hg), min_eq_right (by linarith)]
  rcases le_total x 2 with he | he
  · rw [abs_of_pos (sub_pos.mpr (h.pos_mono hg))] at h₁
    exact ((mul_le_mul hb h₁ hr.le h.hb.le).trans (h.right_vertex hg)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hw)
  exact ((mul_le_mul hc hu hr.le h.hc.le).trans (h.right_tail hg)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hw)

end Angles
end TriangleTrace
