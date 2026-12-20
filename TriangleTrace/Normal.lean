module

public import TriangleTrace.Phase
public import TriangleTrace.Spacing
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

/-! Compactness for bounded holomorphic transforms. Using a single
ultrafilter keeps the phases, edge transforms and clusters simultaneous. -/

@[expose] public section
noncomputable section
open Filter Set Real Metric
open scoped Topology
open Complex (I)

namespace TriangleTrace

lemma ends (u : Ultrafilter ℕ) (x : ℕ → ℝ) : Tendsto x (u : Filter ℕ) atTop ∨
    Tendsto x (u : Filter ℕ) atBot ∨ ∃ a, Tendsto x (u : Filter ℕ) (𝓝 a) := by
  by_cases hh : Tendsto x (u : Filter ℕ) atTop
  · exact .inl hh
  right
  by_cases hl : Tendsto x (u : Filter ℕ) atBot
  · exact .inl hl
  rw [Filter.tendsto_atTop] at hh
  rw [Filter.tendsto_atBot] at hl
  obtain ⟨a, ha⟩ := not_forall.mp hl
  obtain ⟨b, hb⟩ := not_forall.mp hh
  have hu := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp ha)
  have hv := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
  obtain ⟨c, -, hc⟩ := ultra_limit (u := u) (f := x) (isCompact_Icc (a := a) (b := b))
    ((hu.and hv).mono fun _ h => ⟨(lt_of_not_ge h.1).le, (lt_of_not_ge h.2).le⟩)
  exact .inr ⟨c,hc⟩

lemma fixed {ι : Type} [Finite ι] (u : Ultrafilter ℕ) (x : ℕ → ι) :
    ∃ a, ∀ᶠ n in (u : Filter ℕ), x n = a := by
  by_contra! hn
  obtain ⟨n, h⟩ := (eventually_all.mpr hn).exists
  exact h (x n) rfl

theorem normal (u : Ultrafilter ℕ) {F : ℕ → ℂ → ℂ} {B : ℂ → ℝ} {D : Set ℂ}
    (ho : IsOpen D) (hc : ContinuousOn B D) (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ᶠ n in (u : Filter ℕ), ∀ z ∈ D, ‖F n z‖ ≤ B z) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f D ∧ ∀ z ∈ D, ∀ w : ℕ → ℂ,
      Tendsto w (u : Filter ℕ) (𝓝 z) → Tendsto (fun n => F n (w n)) (u : Filter ℕ) (𝓝 (f z)) := by
  have ht (z) (hz : z ∈ D) := ultra_limit (u := u) (f := fun n => F n z)
    (isCompact_closedBall (0:ℂ) (B z)) (hb.mono fun n hn => by simpa using hn z hz)
  choose! f hf hlim using ht
  have hu : TendstoLocallyUniformlyOn F f (u : Filter ℕ) D := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε he z hz
    have hB := (hc.continuousAt (ho.mem_nhds hz)).eventually (gt_mem_nhds (lt_add_one (B z)))
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) hB)
    let M := (2 * (B z + 1)) / r
    have hdist : ∀ᶠ n in (u : Filter ℕ), ∀ w ∈ ball z r, dist (F n w) (F n z) ≤ M * dist w z := by
      filter_upwards [hb] with n hn
      intro w hw
      apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd n).differentiableOn _ hw
      intro y hy
      obtain ⟨hy',hl⟩ := hr' hy
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (by linarith [hn y hy', hn z hz, show B y < B z + 1 from hl])
    let t := {w | M * dist w z < ε/3} ∩ ball z r
    have hn : t ∈ 𝓝[D] z := by
      apply mem_nhdsWithin_of_mem_nhds
      apply inter_mem _ (ball_mem_nhds _ hr)
      exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using he)
    refine ⟨t,hn, ?_⟩
    filter_upwards [hdist, Metric.tendsto_nhds.mp (hlim z hz) (ε/3) (by positivity)] with n hn hx
    rintro w ⟨hw,hrw⟩
    have hd₁ := le_of_tendsto ((hlim w (hr' hrw).1).dist (hlim z hz)) (hdist.mono fun _ h => h w hrw)
    have hd₂ := hn w hrw
    linarith [show M * dist w z < ε/3 from hw, dist_triangle (f w) (f z) (F n w),
      dist_triangle (F n w) (F n z) (f z), dist_comm (F n w) (f z)]
  have h := hu.differentiableOn (Eventually.of_forall fun n => (hd n).differentiableOn) ho
  exact ⟨f, h.analyticOnNhd ho, fun z hz _ hw => hu.tendsto_comp (h.continuousOn z hz) hz
    (by rwa [ho.nhdsWithin_eq hz])⟩

namespace Strip

def base (x : ℝ) := exp (-x) + exp (-x/2)

lemma sin_pos {z : ℂ} (hz : z ∈ Band 0 π) : 0 < sin z.im := sin_pos_of_pos_of_lt_pi hz.1 hz.2

lemma sin_min {y δ : ℝ} (hd : 0 < δ) (hy : y ∈ Icc δ (π-δ)) : sin δ ≤ sin y := by
  rcases le_total y (π/2) with h|h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hy.1
  rw [← sin_pi_sub y]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [hy.2])

lemma mild_of_bound {C : ℝ} (hc : 0 ≤ C) {H : ℂ → ℂ}
    (h : ∀ z ∈ Band 0 π, sin z.im ^ 2 * ‖H z‖ ≤ C * base z.re) : Mild H := by
  intro δ hδ
  refine ⟨C / sin δ ^ 2, by positivity, fun z hz => ?_⟩
  have hp := sin_pos_of_pos_of_lt_pi hδ (by linarith [hz.1,hz.2])
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (sin_min hδ hz) 2)
    (norm_nonneg _)).trans (h z ⟨hδ.trans_le hz.1,by linarith [hz.2]⟩)

structure Limit (l : Filter ℕ) (F : ℕ → ℂ → ℂ) (H : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ H (Band 0 π)
  growth : Mild H
  moving : ∀ z ∈ Band 0 π, ∀ w : ℕ → ℂ, Tendsto w l (𝓝 z) → Tendsto (fun n => F n (w n)) l (𝓝 (H z))

lemma Limit.at_point {l : Filter ℕ} {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ}
    (h : Limit l F H) {z} (hz : z ∈ Band 0 π) : Tendsto (fun n => F n z) l (𝓝 (H z)) :=
  h.moving z hz _ tendsto_const_nhds

lemma compact (u : Ultrafilter ℕ) {F : ℕ → ℂ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ n, Differentiable ℂ (F n)) (hb : ∀ᶠ n in (u : Filter ℕ),
      ∀ z ∈ Band 0 π, sin z.im ^ 2 * ‖F n z‖ ≤ C * base z.re) :
    ∃ H, Limit (u : Filter ℕ) F H := by
  let B (z : ℂ) := C * base z.re / sin z.im ^ 2
  have hB : ContinuousOn B (Band 0 π) := by
    unfold B base
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun z hz => (pow_pos (sin_pos hz) 2).ne'
  obtain ⟨H, hH, ht⟩ := normal u (band_open _ _) hB hd (hb.mono fun n hn z hz => by
    unfold B; rw [le_div_iff₀ (pow_pos (sin_pos hz) 2), mul_comm]; exact hn z hz)
  refine ⟨H,hH,mild_of_bound hc (fun z hz => ?_),ht⟩
  exact le_of_tendsto (((ht z hz (fun _ => z) tendsto_const_nhds).norm).const_mul _)
    (hb.mono fun n hn => hn z hz)

end Strip
end TriangleTrace
