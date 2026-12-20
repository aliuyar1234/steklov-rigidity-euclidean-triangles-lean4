module

public import TriangleTrace.Laurent
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Two periodic products of a solution of the corner equation. The
antiperiodic product has only two modes. Its size on the real axis also
kills the two possible outer modes of the periodic product. -/

@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
open Complex (I)

namespace TriangleTrace.Strip

variable {a p h : ℝ} {F U V : ℂ → ℂ}

lemma extend_band {l u : ℝ} {G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Band l u))
    (hG : AnalyticOnNhd ℂ G (Band l u)) (ha : 0 < a) (hl : l ≤ h) (hu : h+a ≤ u)
    (he : ∀ z : ℂ, z.im ∈ Ioc h (h+a) → F z = G z) : EqOn F G (Band l u) := by
  let z := liftPoint 0 (h + a/2)
  have hz : z ∈ Band h (h+a) := by
    simp only [z, Band, mem_ofPred_eq, lift_im, mem_Ioo]; constructor <;> linarith
  apply hF.eqOn_of_preconnected_of_eventuallyEq hG (band_connected _ _)
    (show z ∈ Band l u from ⟨hl.trans_lt hz.1, hz.2.trans_le hu⟩)
  exact ((band_open _ _).eventually_mem hz).mono fun w hw => he _ (Ioo_subset_Ioc_self hw)

lemma small (ha : 0 < a) (hp : p*a = π) (hp' : 1 < p)
    (hd : AnalyticOnNhd ℂ F (Band 0 π)) (hh : 0 < h) (hk : h+a < π)
    (hsgn : (∀ x, F (liftPoint x (h+a)) = F (liftPoint x h)) ∨
      ∀ x, F (liftPoint x (h+a)) = -F (liftPoint x h))
    (hg : Growth F h a 1) : ∃ c, ∀ z ∈ Band 0 π, F z = c := by
  have hd' (z : ℂ) (hz : z.im ∈ Icc h (h+a)) := (hd z
    ⟨hh.trans_le hz.1, hz.2.trans_lt hk⟩).differentiableAt
  rcases hsgn with h₁|h₂
  · obtain ⟨c, hc⟩ := truncate (s := 0) ha hp hd' (by simpa [rise] using h₁) hg {0}
      (fun n hn => by
        simp at hn
        rw [lt_abs]
        rcases lt_or_gt_of_ne hn with hl|hr
        · right; nlinarith [show (n : ℝ) ≤ -1 by exact_mod_cast (show n ≤ -1 by omega)]
        · left; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)])
    exact ⟨c 0, fun _ hz => extend_band hd (analyticOnNhd_const) ha hh.le hk.le
      (fun z hz => by simpa [rise] using hc z hz) hz⟩
  · obtain ⟨c, hc⟩ := truncate (s := p) ha hp hd' (by
      simpa [rise, ← mul_assoc, ← Complex.ofReal_mul, hp, Complex.exp_pi_mul_I] using h₂) hg ∅
      (fun n _ => by
        rw [lt_abs]
        rcases le_or_gt 0 n with hl|hr
        · left; nlinarith [show (0:ℝ) ≤ n by exact_mod_cast hl]
        · right; nlinarith [show (n : ℝ) ≤ -1 by exact_mod_cast (show n ≤ -1 by omega)])
    exact ⟨0, fun _ hz => extend_band hd analyticOnNhd_const ha hh.le hk.le
      (fun z hz => by simpa using hc z hz) hz⟩

def Channel (F : ℂ → ℂ) (a p : ℝ) (u : ℂ) : Prop :=
  AnalyticOnNhd ℂ F (Band (-a) a) ∧ Growth F (-a/2) a (p+2) ∧
    ∀ z : ℂ, z.im = -a/2 → F (z+a*I) = u * F z

private lemma expand {s : ℝ} (ha : 0 < a) (hp : p*a = π)
    (hd : Channel F a p (rise s (a*I))) (S : Finset ℤ) (hS : ∀ n ∉ S, p+2 < |s+2*(n:ℤ)*p|) :
    ∃ c : ℤ → ℂ, ∀ z ∈ Band (-a) a, F z = ∑ n ∈ S, c n * rise (s+2*n*p) z := by
  obtain ⟨hF, hg, he⟩ := hd
  obtain ⟨c,hc⟩ := truncate ha hp (fun z hz => (hF z ⟨by linarith [hz.1],
    by linarith [hz.2]⟩).differentiableAt) (s := s) (fun x => by
      rw [← he _ (lift_im x _), show liftPoint x (-a/2+a) = liftPoint x (-a/2)+a*I by
        unfold liftPoint; push_cast; ring]) hg S hS
  refine ⟨c, fun z hz => extend_band hF ?_ ha (by linarith) (by linarith) hc hz⟩
  apply DifferentiableOn.analyticOnNhd _ (band_open _ _)
  unfold rise; fun_prop

private lemma vanish_outer {A B C D E : ℂ} (hp : 0 < p)
    (he : ∀ x : ℝ, ‖A * rise (2*p) x + B * rise (-2*p) x + C‖ ^ 2 =
      ‖D * rise p x + E * rise (-p) x‖ * ‖E * rise p x + D * rise (-p) x‖) : A = 0 := by
  let e (r x : ℝ) := rise r x
  have ht {r : ℝ} (hr : r < 0) : Tendsto (e r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [e, rise_norm, Complex.ofReal_re, Function.comp_def, id] using
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
  have tt (D E : ℂ) : Tendsto (fun x => D * e (-p) x + E * e (-3*p) x) atTop (𝓝 0) := by
    simpa using ((ht (neg_neg_of_pos hp)).const_mul D).add ((ht (show -3*p < 0 by linarith)).const_mul E)
  have ht₁ := ((ht (show -4*p < 0 by linarith)).const_mul B).const_add A
  have ht₂ := (ht (show -2*p < 0 by linarith)).const_mul C
  have ht₃ := ((ht₁.add ht₂).norm.pow 2)
  have ht₄ := (tt D E).norm.mul (tt E D).norm
  have hh (r s x : ℝ) : e (r+s) x = e r x * e s x := by
    simp only [e, rise, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hx (x : ℝ) : ‖A + B * e (-4*p) x + C * e (-2*p) x‖ ^ 2 =
      ‖D * e (-p) x + E * e (-3*p) x‖ * ‖E * e (-p) x + D * e (-3*p) x‖ := by
    have hh₁ (X Y : ℂ) : X * e (-p) x + Y * e (-3*p) x =
        (X * rise p x + Y * rise (-p) x) * e (-2*p) x := by
      change _ = (X * e p x + Y * e (-p) x) * _
      rw [add_mul, mul_assoc, mul_assoc Y, ← hh, ← hh, show p+-2*p = -p by ring,
        show -p+-2*p = -3*p by ring]
    have hh₂ : A + B * e (-4*p) x + C * e (-2*p) x =
        (A * rise (2*p) x + B * rise (-2*p) x + C) * e (-2*p) x := by
      change _ = (A * e (2*p) x + B * e (-2*p) x + C) * _
      rw [add_mul, add_mul, mul_assoc, mul_assoc B, ← hh, ← hh, show 2*p+-2*p = 0 by ring,
        show -2*p+-2*p = -4*p by ring, show e 0 x = 1 by simp [e, rise], mul_one]
    rw [hh₁, hh₁, hh₂, norm_mul, mul_pow, he, norm_mul, norm_mul]
    ring
  simpa using tendsto_nhds_unique (ht₃.congr' (Eventually.of_forall hx)) ht₄

theorem products (ha : 0 < a) (hp : p*a = π) (hp' : 1 < p)
    (hU : Channel U a p 1) (hV : Channel V a p (-1))
    (he : ∀ x : ℝ, ‖U x‖ ^ 2 = ‖V x‖ * ‖V (-x)‖) :
    ∃ D E : ℂ, ∀ z ∈ Band (-a) a, U z = U 0 ∧ V z = D * rise p z + E * rise (-p) z := by
  obtain ⟨c, hc⟩ := expand (s := 0) ha hp (by simpa [rise] using hU) {1,-1,0} (fun n hn => by
    simp at hn
    rw [lt_abs]
    rcases show n ≤ -2 ∨ 2 ≤ n by omega with hl|hr
    · right; nlinarith [show (n:ℝ) ≤ -2 by exact_mod_cast hl]
    · left; nlinarith [show (2:ℝ) ≤ n by exact_mod_cast hr])
  obtain ⟨d, hd⟩ := expand (s := p) ha hp (by
    simpa [rise, ← mul_assoc, ← Complex.ofReal_mul, hp, Complex.exp_pi_mul_I] using hV) {0,-1}
    (fun n hn => by
      simp at hn
      rw [lt_abs]
      rcases show n ≤ -2 ∨ 1 ≤ n by omega with hl|hr
      · right; nlinarith [show (n:ℝ) ≤ -2 by exact_mod_cast hl]
      · left; nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hr])
  have hu (z) (hz : z ∈ Band (-a) a) : U z = c 1 * rise (2*p) z + c (-1) * rise (-2*p) z + c 0 := by
    simpa [← add_assoc, ← neg_mul, show ∀ z, rise 0 z = 1 from fun z => by simp [rise]] using hc z hz
  have hv (z) (hz : z ∈ Band (-a) a) : V z = d 0 * rise p z + d (-1) * rise (-p) z := by
    simpa [show p + -(2 * p) = -p by ring] using hd z hz
  have hm (x : ℝ) : (x:ℂ) ∈ Band (-a) a := by simp [Band, ha]
  have hn (r x : ℝ) : rise r ↑(-x : ℝ) = rise (-r) x := by simp [rise]
  have he' (x : ℝ) := he x
  simp only [hu _ (hm _), hv _ (hm _), ← Complex.ofReal_neg, hn, neg_neg] at he'
  have h₁ : c 1 = 0 := vanish_outer (D := d 0) (E := d (-1)) (B := c (-1)) (C := c 0)
    (by linarith : 0 < p) (fun x => by rw [he' x, add_comm (d (-1) * _)])
  have h₂ : c (-1) = 0 := vanish_outer (D := d 0) (E := d (-1)) (B := c 1) (C := c 0)
    (by linarith : 0 < p) (fun x => by
      have h := he' (-x)
      simp only [hn, neg_mul, neg_neg] at h
      rw [← neg_mul] at h
      rw [add_comm (c (-1) * _), h, mul_comm, add_comm (d (-1) * _)])
  exact ⟨d 0, d (-1), fun z hz => ⟨by simp [hu z hz, hu 0 (by simpa using hm 0), h₁, h₂], hv _ hz⟩⟩

end TriangleTrace.Strip
