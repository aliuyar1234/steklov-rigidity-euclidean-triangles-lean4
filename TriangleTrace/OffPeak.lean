module

public import TriangleTrace.Samples
public import TriangleTrace.Envelope

/-! A square-summable estimate on real samples separated by d from
the three centres 0, R and -R. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate

namespace TriangleTrace
open Strip

def tail (d : ℝ) := exp (-3 * log d / 4)

lemma tail_pos (d) : 0 < tail d := exp_pos _

lemma tail_lower {d : ℝ} (hd : 1 ≤ d) : 1 ≤ d * tail d := by
  have h := log_nonneg hd
  have h' := exp_le_exp.mpr (show -log d ≤ -3*log d/4 by linarith)
  rw [exp_neg,exp_log (by linarith : 0 < d), ← one_div,div_le_iff₀ (by linarith : 0 < d),mul_comm] at h'
  exact h'

lemma tail_weight {r R d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hr : d ≤ r) (hg : d ≤ |r-R|) :
    (r/R+1) * weight 0 (log (r/R)) ≤ 8 * |r-R| * tail d := by
  have h₁ : 0 < R := by linarith
  have h₂ : 0 < d := by linarith
  have h₃ := h₂.trans_le hr
  have hd₁ := tail_lower hd
  have hg₁ := hd₁.trans (mul_le_mul_of_nonneg_right hg (tail_pos _).le)
  have hr₁ := hd₁.trans (mul_le_mul_of_nonneg_right hr (tail_pos _).le)
  let x := log (r/R)
  have he : exp x = r/R := exp_log (div_pos h₃ h₁)
  have heq : (r/R+1) * weight 0 x = 1 + exp (x/4) + exp (-x) + exp (-3*x/4) := by
    rw [← he,weight,zero_mul,add_zero,add_mul,one_mul,mul_add,← exp_add,← exp_add,
      add_neg_cancel,exp_zero,show x+-3*x/4 = x/4 by ring]; ring
  rw [heq]
  rcases le_total 0 x with hx|hx
  · have ha : exp (x/4) ≤ 2 * |r-R| * tail d := by
      rcases le_total r (2*R) with h|h
      · have hb := (exp_le_exp.mpr (show x/4 ≤ x by linarith)).trans
          (he.trans_le ((div_le_iff₀ h₁).mpr h))
        linarith
      have hl : x ≤ log r := by unfold x; rw [log_div h₃.ne' h₁.ne']; linarith [log_nonneg hR]
      have hh : exp (x/4) ≤ r * tail d := by
        calc
          _ ≤ exp (log r + -3*log d/4) := exp_le_exp.mpr (by linarith [log_le_log h₂ hr])
          _ = _ := by rw [exp_add,exp_log h₃]; rfl
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (r-R)]) (tail_pos _).le)
    linarith [exp_le_one_iff.mpr (by linarith : -x ≤ 0),
      exp_le_one_iff.mpr (by linarith : -3*x/4 ≤ 0)]
  have ha : exp (-x) ≤ 2 * |r-R| * tail d := by
    rw [exp_neg,he,inv_div]
    calc
      _ ≤ 1 + |r-R|/r := by field_simp; linarith [neg_le_abs (r-R)]
      _ ≤ _ := by
        have ht : |r-R|/r ≤ |r-R| * tail d := by
          rw [div_le_iff₀ h₃, mul_assoc,mul_comm (tail _)]
          exact le_mul_of_one_le_right (abs_nonneg _) hr₁
        linarith
  linarith [exp_le_one_iff.mpr (by linarith : x/4 ≤ 0),
    exp_le_exp.mpr (by linarith : -3*x/4 ≤ -x)]

variable {T : Triangle} {B : ℝ} {F : Ray → ℂ → ℂ}

def rayCost (T : Triangle) (B : ℝ) (i : Ray) := B / sin (T.opening i)^2
def sideCost (T : Triangle) (B : ℝ) (i : Ray) := (rayCost T B i + rayCost T B (back i)) * 8
def totalCost (T : Triangle) (B : ℝ) := sideCost T B 0 + sideCost T B 2 + sideCost T B 4

lemma Envelope.ray (h : Envelope B F) (T : Triangle) (i j) {w : ℝ} (hw : 0 < w) :
    ‖F j (T.turnQ i * w)‖ ≤ rayCost T B i * weight 0 (log w) := by
  have hs := sin_pos_of_pos_of_lt_pi (T.opening_mem i).1 (T.opening_mem i).2
  have hb := h j (liftPoint (log w) (T.opening i)) (by simpa [Band] using T.opening_mem i)
  rw [height,lift_im,lift_re,exp_lift,exp_log hw,mul_comm (w:ℂ)] at hb
  rw [rayCost,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hs 2),mul_comm]
  exact hb

lemma component_bound (hB : 0 < B) {R r d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hr : d ≤ r) (hg : d ≤ |r-R|)
    {e : BoundarySpace} (hp : Packet T R (T.transform e R)) (h : Envelope B (T.transform e R)) (i) :
    ‖T.component e i r‖ ≤ sideCost T B i * tail d := by
  have h₀ : 0 < r := by linarith
  have ht := hp.edge_norm i (w := ↑(r/R)) (by simp)
  have hw := div_pos h₀ hp.pos
  rw [Complex.conj_ofReal, T.transform_at e i r hp.pos, norm_mul (R:ℂ), ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,Complex.norm_of_nonneg hp.pos.le,
    Complex.norm_of_nonneg hw.le,← mul_assoc,← abs_of_nonneg hp.pos.le,← abs_mul,
    abs_of_nonneg hp.pos.le, sub_mul,div_mul_cancel₀ _ hp.pos.ne',one_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < |r-R| by linarith)
  refine ht.trans ((mul_le_mul_of_nonneg_left (add_le_add (h.ray T i _ hw)
    (h.ray T (back i) _ hw)) (by positivity)).trans ?_)
  rw [← add_mul, mul_left_comm]
  have hn : 0 ≤ rayCost T B i + rayCost T B (back i) := by unfold rayCost; positivity
  exact (mul_le_mul_of_nonneg_left (tail_weight hR hd hr hg) hn).trans (by unfold sideCost; exact le_of_eq (by ring))

lemma sample_bound (hB : 0 < B) {R r d : ℝ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hr : d ≤ |r|)
    (hg : d ≤ abs (|r|-R)) {e : BoundarySpace} (hp : Packet T R (T.transform e R))
    (h : Envelope B (T.transform e R)) : ‖sample e r‖ ≤ totalCost T B * tail d := by
  rw [sample_abs,T.decomposition,totalCost,add_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  all_goals rw [norm_mul,cis_norm,one_mul]; exact component_bound hB hR hd hr hg hp h _

end TriangleTrace
