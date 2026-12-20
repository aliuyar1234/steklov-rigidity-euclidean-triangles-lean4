module

public import TriangleTrace.Zoom

/-! Uniform bound on every ray for all packets at sufficiently high
frequency. A sequence of unbounded peaks would have a nonzero limit;
the three possible limits of its logarithmic radius all rule this out. -/

@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology
open Complex (I)

namespace TriangleTrace
open Strip

lemma Strip.Limit.unshift {l : Filter ℕ} {X G : ℕ → ℝ} {x : ℝ} {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ}
    (ht : Limit l (fun n => zoom (F n) (X n) (G n)) H) (hx : Tendsto X l (𝓝 x)) :
    Limit l (fun n => zoom (F n) 0 (G n)) (fun z => H (z-x)) := by
  have hm (z : ℂ) (hz : z ∈ Band 0 π) : z-x ∈ Band 0 π := by simpa [Band] using hz
  refine ⟨fun z hz => (ht.analytic _ (hm z hz)).comp (f := fun v : ℂ => v-x)
    (show AnalyticAt ℂ (fun v : ℂ => v-x) z by fun_prop), ?_, ?_⟩
  · intro δ hd
    obtain ⟨b,hb,h⟩ := ht.growth δ hd
    refine ⟨b*(exp x + exp (x/2)),by positivity,fun z hz => ?_⟩
    refine (h (z-x) (by simpa using hz)).trans ?_
    rw [Complex.sub_re,Complex.ofReal_re,neg_sub,sub_eq_add_neg, add_div, exp_add,exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    rw [add_mul,mul_add,mul_add]
    linarith [mul_pos (exp_pos x) (exp_pos (-z.re/2)),mul_pos (exp_pos (x/2)) (exp_pos (-z.re))]
  intro z hz w hw
  have h := hw.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hx)
  refine (ht.moving _ (hm z hz) _ h).congr' (Eventually.of_forall fun n => ?_)
  simp only [zoom,Function.comp_apply,exp_zero,Complex.ofReal_one,one_mul,Complex.ofReal_exp,
    ← Complex.exp_add,add_sub_cancel]

namespace Peak

variable {T : Triangle} {u : Ultrafilter ℕ} {H : Ray → ℂ → ℂ} {P : ∀ n : ℕ, Peak T (n+1)}

lemma nonzero (ht : ∀ i, Limit (u : Filter ℕ) (fun n => (P n).Z i) (H i)) :
    ∃ i, ∃ z ∈ Band 0 π, H i z ≠ 0 := by
  obtain ⟨i,hi⟩ := fixed u (fun n => (P n).i)
  obtain ⟨y,hy,hy'⟩ := ultra_limit (u := u) (f := fun n => (P n).Y)
    (isCompact_Icc (a := 0) (b := π/2)) (Eventually.of_forall fun n =>
      ⟨(P n).lower.1.le,(P n).lower.2⟩)
  have hmove (j) (v : ℕ → ℝ) (a : ℝ) (ha : a ∈ Ioo (0:ℝ) π) (hv : Tendsto v (u : Filter ℕ) (𝓝 a)) :=
    (ht j).moving (a*I) (by simpa [Band] using ha) (fun n => v n * I)
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).mul_const I)
  have hs := Real.continuous_sin.continuousAt.tendsto.comp hy'
  have h₀ : 0 < y := by
    rcases hy.1.eq_or_lt with h|h
    · subst y
      have h₁ := hmove (other i) (fun n => T.opening i+(P n).Y) _ (T.opening_mem i)
        (by simpa using hy'.const_add (T.opening i))
      have h₂ := hmove (other (back i)) (fun n => T.opening (back i)-(P n).Y) _
        (T.opening_mem (back i)) (by simpa using hy'.const_sub (T.opening (back i)))
      have hh := (hs.const_mul 4).mul (h₁.norm.add h₂.norm)
      have hx := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := 1)) hh (hi.mono fun n hn => by
        have h := (P n).lower_near; rw [hn] at h; exact h)
      norm_num at hx
    exact h
  have hm : y ∈ Ioo (0:ℝ) π := ⟨h₀,by linarith [hy.2,pi_pos]⟩
  refine ⟨i,y*I,by simpa [Band] using hm,fun he => ?_⟩
  have ht' := hmove i _ y hm hy'
  have hx := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := 1))
    (((hs.pow 2).const_mul 2).mul ht'.norm) (hi.mono fun n hn => by
      have h := (P n).lower_norm; rw [hn] at h; exact h)
  norm_num [he] at hx

lemma high_end (ht : ∀ i, Limit (u : Filter ℕ) (fun n => (P n).Z i) (H i))
    (hs : Shift T 1 0 H) (hx : Tendsto (fun n => (P n).X) (u : Filter ℕ) atTop)
    (i) (z) (hz : z ∈ Band 0 π) : H i z = 0 := by
  obtain ⟨b,hb⟩ := extreme (T := T) (H := fun j z => Complex.exp z * H j z)
    (fun j z hz => (show AnalyticAt ℂ Complex.exp z by fun_prop).mul ((ht j).analytic z hz))
    (fun j _ _ hh hk => (mild_growth (ht j).growth hh hk).2) (.inl rfl)
    (fun j v hv => by simpa using (hs j v hv).symm) i
  have h (x : ℝ) : ‖b‖ ≤ exp (x/4) + exp (x/2) := by
    let w := liftPoint x (π/2)
    have hw : w ∈ Band 0 π := by simp [w,Band,pi_pos]
    have ht' := (ht i).at_point hw
    have hlim := ((tendsto_exp_neg_atTop_nhds_zero.comp (hx.atTop_div_const (by norm_num : (0:ℝ) < 4))).mul_const
      (exp (-x))).add_const (exp (-3*x/4)) |>.add_const (exp (-x/2))
    have hn := le_of_tendsto_of_tendsto' ht'.norm hlim (fun n => by
      have h := ((P n).upper i w hw).trans (weight_sharp (P n).tilt.1.le _ _)
      simpa [w,neg_div] using h)
    rw [← hb w hw,norm_mul,Complex.norm_exp,lift_re]
    simp only [zero_mul,zero_add] at hn
    refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
    rw [mul_add, ← exp_add, ← exp_add, show x + -3*x/4 = x/4 by ring,show x + -x/2 = x/2 by ring]
  have hlim := (tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0:ℝ) < 4))).add
    (tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0:ℝ) < 2)))
  have hb₀ : b = 0 := norm_le_zero_iff.mp (by simpa using ge_of_tendsto' hlim h)
  exact (mul_eq_zero.mp ((hb z hz).trans hb₀)).resolve_left (Complex.exp_ne_zero _)

lemma low_end (ht : ∀ i, Limit (u : Filter ℕ) (fun n => (P n).Z i) (H i))
    (hs : Shift T 0 1 H) (i) (z) (hz : z ∈ Band 0 π) : H i z = 0 := by
  obtain ⟨b,hb⟩ := extreme (T := T) (H := H) (fun j => (ht j).analytic)
    (fun j _ _ hh hk => (mild_growth (ht j).growth hh hk).1) (.inr rfl)
    (fun j v hv => by simpa using (hs j v hv).symm) i
  obtain ⟨C,-,hc⟩ := (ht i).growth (π/2) (by positivity)
  have hh (x : ℝ) : ‖b‖ ≤ C * (exp (-x) + exp (-(x/2))) := by
    have hm : liftPoint x (π/2) ∈ Band 0 π := by simp [Band,pi_pos]
    simpa only [hb _ hm,lift_re,neg_div] using hc (liftPoint x (π/2)) (by rw [lift_im]; constructor <;> linarith)
  have hlim := (tendsto_exp_neg_atTop_nhds_zero.add
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))).const_mul C
  exact (hb z hz).trans (norm_le_zero_iff.mp (by simpa using ge_of_tendsto' hlim hh))

end Peak

def Envelope (C : ℝ) (F : Ray → ℂ → ℂ) := ∀ i, ∀ z ∈ Band 0 π, height (F i) z ≤ C * weight 0 z.re

theorem envelope (T : Triangle) : ∃ C : ℝ, 0 < C ∧ ∀ R F, C ≤ R → Packet T R F → Envelope C F := by
  by_contra! hn
  have ex (n : ℕ) : Nonempty (Peak T (n+1)) := by
    obtain ⟨R,F,hR,hp,hf⟩ := hn (n+1) (by positivity)
    unfold Envelope at hf
    push Not at hf
    obtain ⟨j,w,hw,h⟩ := hf
    exact select_peak hp (by positivity) hR hw h
  let P (n) := Classical.choice (ex n)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨H,ht⟩ := Peak.limits u P
  obtain ⟨i,z,hz,hne⟩ := Peak.nonzero ht
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) (u : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one (n:ℝ)).le)
      (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
  have hm := tendsto_atTop_mono (fun n => (P n).high.le) hu
  have hr := tendsto_atTop_mono (fun n => (P n).frequency) (hm.atTop_div_const (by norm_num))
  have hg : ∀ᶠ n in (u : Filter ℕ), 1 ≤ (P n).G * exp (P n).X :=
    (hm.eventually (eventually_ge_atTop 1)).mono fun n h => h.trans (P n).scale
  have hp := fun n => (P n).packet
  apply hne
  rcases ends u (fun n => (P n).X) with hx|hx|⟨x,hx⟩
  · refine Peak.high_end ht (limit_shift hp hr hg ht (tendsto_exp_neg_atTop_nhds_zero.comp hx) ?_) hx i z hz
    simp [exp_neg,(exp_pos _).ne']
  · refine Peak.low_end ht (limit_shift hp hr hg ht tendsto_const_nhds ?_) i z hz
    simpa using hx
  have hG : Tendsto (fun n => (P n).G) (u : Filter ℕ) atTop := by
    apply tendsto_atTop_mono' _ _ (hm.atTop_mul_const (exp_pos (-(x+1))))
    filter_upwards [hx.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (neg_le_neg (le_of_lt hn))).trans
      (weight_first (P n).tilt.1.le _)) (P n).mpos.le
  have hs := overload hp (tendsto_atTop_mono (fun n => (P n).large) hu) hG
    (fun j => (ht j).unshift hx) i (z+x) (by simpa [Band] using hz)
  simpa using hs

end TriangleTrace
