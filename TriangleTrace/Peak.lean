module

public import TriangleTrace.Propagation

/-! A near-maximum of the weighted transform, regularized by a small
multiple of the initial L² bound. Scaling by its size gives a normal
family, even if its radius goes to zero or infinity. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ComplexConjugate
open Complex (I)

namespace TriangleTrace
open Strip

def weight (η x : ℝ) := exp (-x) + exp (-3*x/4) + η * exp (-x/2)
def height (F : ℂ → ℂ) (z : ℂ) := sin z.im ^ 2 * ‖F (Complex.exp z)‖

lemma weight_first {η : ℝ} (he : 0 ≤ η) (x : ℝ) : exp (-x) ≤ weight η x := by
  unfold weight; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (exp_pos _).le) (by positivity)

lemma weight_pos' {η : ℝ} (he : 0 ≤ η) (x : ℝ) : 0 < weight η x :=
  (exp_pos _).trans_le (weight_first he x)

lemma mid_base (x : ℝ) : exp (-3*x/4) ≤ Strip.base x := by
  unfold Strip.base
  rcases le_total 0 x with h|h
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
  exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le

lemma weight_base {η : ℝ} (he : η ≤ 1) (x : ℝ) : weight η x ≤ 2 * Strip.base x := by
  have h := mid_base x
  unfold weight Strip.base at *
  linarith [mul_le_of_le_one_left (exp_pos (-x/2)).le he]

lemma weight_add (η x y : ℝ) : weight η (x+y) = exp (-x) * exp (-y) +
    exp (-3*x/4) * exp (-3*y/4) + η * exp (-x/2) * exp (-y/2) := by
  simp only [weight, neg_add, mul_add, add_div, exp_add, mul_assoc]

lemma weight_shift {η : ℝ} (he : 0 ≤ η) (x y : ℝ) : weight η (x+y) ≤ weight η x * Strip.base y := by
  rw [weight_add, weight, add_mul, add_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left (mid_base _) (exp_pos _).le))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (by positivity))

lemma weight_sharp {η : ℝ} (he : 0 ≤ η) (x y : ℝ) : weight η (x+y) / weight η x ≤
    exp (-x/4) * exp (-y) + exp (-3*y/4) + exp (-y/2) := by
  have ht : exp (-x) ≤ exp (-x/4) * weight η x := by
    rw [show exp (-x) = exp (-x/4) * exp (-3*x/4) by rw [← exp_add]; congr 1; ring]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold weight; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (exp_pos _).le) (by positivity)
  rw [weight_add, div_le_iff₀ (weight_pos' he _), add_mul, add_mul, mul_right_comm (exp (-x/4)),
    mul_comm (exp (-3*y/4)), mul_comm (exp (-y/2))]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)) (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  · unfold weight; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (exp_pos _).le) (by positivity)
  unfold weight; exact le_add_of_nonneg_left (by positivity)

variable {T : Triangle} {R B : ℝ} {F : Ray → ℂ → ℂ}

lemma Packet.initial (hp : Packet T R F) (i) (z : ℂ) (hz : z ∈ Band 0 π) :
    height (F i) z ≤ √R * exp (-z.re/2) := by
  have hh := hp.decay i _ (exp_im_pos hz)
  rw [Complex.exp_im] at hh
  have hs := Strip.sin_pos hz
  have hl := sin_le_one z.im
  have ht : sin z.im ^ 4 ≤ sin z.im := pow_le_of_le_one hs.le hl (by decide)
  have hR := hp.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [height, mul_pow, mul_pow, sq_sqrt hR.le, sq (exp _), ← exp_add,
    show -z.re/2 + -z.re/2 = -z.re by ring, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _),
    ← pow_mul]
  rw [show 2*2 = (4:ℕ) by decide]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
    (exp_pos _).le).trans (by convert hh using 1; ring)

structure Peak (T : Triangle) (B : ℝ) where
  R : ℝ
  F : Ray → ℂ → ℂ
  packet : Packet T R F
  large : B ≤ R
  η : ℝ
  tilt : η ∈ Ioc (0:ℝ) 1
  M : ℝ
  high : B < M
  major : ∀ i, ∀ z ∈ Band 0 π, height (F i) z ≤ M * weight η z.re
  i : Ray
  X : ℝ
  Y : ℝ
  lower : Y ∈ Ioc (0:ℝ) (π/2)
  peak : M * weight η X ≤ 2 * height (F i) (liftPoint X Y)

lemma select_peak (hp : Packet T R F) (hb : 0 < B) (hr : B ≤ R) {j : Ray} {w : ℂ}
    (hw : w ∈ Band 0 π) (h : B * weight 0 w.re < height (F j) w) : Nonempty (Peak T B) := by
  have ho : Continuous (fun η => B * weight η w.re) := by unfold weight; fun_prop
  have ha : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  have hb' : ∀ᶠ η in 𝓝 (0:ℝ), η < 1 := gt_mem_nhds zero_lt_one
  have hc := (ho.tendsto 0).eventually (gt_mem_nhds h)
  obtain ⟨η, hη, hη', h'⟩ := (ha.and ((hb'.and hc).filter_mono nhdsWithin_le_nhds)).exists
  let s := {a | ∃ i, ∃ z ∈ Band 0 π, a = height (F i) z / weight η z.re}
  have hs : BddAbove s := by
    refine ⟨√R / η, ?_⟩
    rintro _ ⟨i,z,hz,rfl⟩
    rw [div_le_div_iff₀ (weight_pos' hη.le _) hη]
    refine (mul_le_mul_of_nonneg_right (hp.initial i z hz) hη.le).trans ?_
    rw [mul_assoc, mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sqrt_nonneg _)
  let M := sSup s
  have hmem : height (F j) w / weight η w.re ∈ s := ⟨j,w,hw,rfl⟩
  have hm : B < M := ((lt_div_iff₀ (weight_pos' hη.le _)).mpr h').trans_le (le_csSup hs hmem)
  obtain ⟨_,⟨i,z,hz,rfl⟩,ht⟩ := exists_lt_of_lt_csSup ⟨_,hmem⟩ (show M/2 < M by linarith)
  rw [lt_div_iff₀ (weight_pos' hη.le _)] at ht
  have ht' : M * weight η z.re ≤ 2 * height (F i) z := by linarith
  have hmaj (k) (v : ℂ) (hv : v ∈ Band 0 π) : height (F k) v ≤ M * weight η v.re :=
    (div_le_iff₀ (weight_pos' hη.le _)).mp (le_csSup hs ⟨k,v,hv,rfl⟩)
  rcases le_total z.im (π/2) with hl|hl
  · exact ⟨R,F,hp,hr,η,⟨hη,le_of_lt hη'⟩,M,hm,hmaj,i,z.re,z.im,⟨hz.1,hl⟩,by
      simpa [liftPoint] using ht'⟩
  refine ⟨R,F,hp,hr,η,⟨hη,le_of_lt hη'⟩,M,hm,hmaj,i,z.re,π-z.im,
    ⟨sub_pos.mpr hz.2,by linarith⟩,?_⟩
  have he : liftPoint z.re (π-z.im) = π*I + conj z := by apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [height, lift_im, sin_pi_sub, he, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_conj, neg_one_mul, hp.real, Complex.norm_conj]
  exact ht'

end TriangleTrace
