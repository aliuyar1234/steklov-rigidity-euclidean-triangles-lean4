module

public import TriangleTrace.Scattering
public import TriangleTrace.Independence

/-! The spectral cluster condition, derived directly from the Cartesian
weak problem. All limits for a translated block use the same ultrafilter. -/

@[expose] public section
noncomputable section
open Filter Real
open scoped Topology ComplexConjugate Matrix ContDiff

namespace TriangleTrace

variable {T : Triangle} {σ : ℕ → ℝ} {u : Ultrafilter ℕ} {p : ℝ → ℂ} {X : ℕ → ℝ}

private lemma limiting_vectors (hs : T.Spectrum σ) (k : ℕ) {j : ℕ → ℕ}
    (hj : Tendsto j (u : Filter ℕ) atTop)
    (hx : ∀ l : Fin (k+1), Tendsto (fun n => freq T.L σ (j n + l) - X n) (u : Filter ℕ) (𝓝 0))
    (hp : ∀ m, Tendsto (fun n => phaseAt (X n) m) (u : Filter ℕ) (𝓝 (p m))) :
    ∃ v : Fin (k+1) → Ray → ℂ, LinearIndependent ℂ v ∧ ∀ l, T.graph p *ᵥ v l = 0 := by
  obtain ⟨e,_,he⟩ := hs.2.2.2
  let R (l : Fin (k+1)) (n) := freq T.L σ (j n + l)
  let E (l : Fin (k+1)) (n) := e (j n + l + 1)
  have ho (n) : Orthonormal ℝ (fun l => E l n) :=
    e.orthonormal.comp (fun l : Fin (k+1) => j n + l + 1)
      (fun a b hab => Fin.ext (by dsimp at hab; omega))
  have hf (l : Fin (k+1)) (r) : Tendsto (fun n => sample (E l n) r) (u : Filter ℕ) (𝓝 0) :=
    (sample_fixed e r).comp (tendsto_atTop_mono (g := fun n => j n + l + 1) (by intro; omega) hj)
  have hr (l) : Tendsto (R l) (u : Filter ℕ) atTop :=
    hs.unbounded.comp (tendsto_atTop_mono (fun n => Nat.le_add_right (j n) l.val) hj)
  have hq (l n) : Packet T (R l n) (T.transform (E l n) (R l n)) :=
    (he _).packet ((ho n).norm_eq_one l) (hs.positive _)
  choose H ht using fun l => packet_limits (hq l) (hr l)
  let v (l) := amplitude T (H l)
  have hd (l i) : Tendsto (fun n => cis (R l n * T.len i)) (u : Filter ℕ)
      (𝓝 (conj (p (T.len i)))) := by
    have h := cis_cont.continuousAt.tendsto.comp ((hx l).mul_const (T.len i))
    rw [zero_mul,cis_zero] at h
    have hh := ((hp (T.len i)).conj.mul h)
    rw [mul_one] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    simp only [phaseAt,cis_neg,starRingEnd_self_apply,Function.comp_apply,← cis_add]
    unfold R; congr 1; ring
  have hprop (l i) : v l i + conj (p (T.len i)) * conj (v l (back i)) = 0 :=
    propagation (hq l) (ht l) i (hd l i)
  refine ⟨v,amplitude_independent hprop (amplitude_real hq hr hx ht ho hf),fun l => ?_⟩
  funext i
  rw [T.graph_action,Pi.zero_apply]
  have h := congrArg (starRingEnd ℂ) (hprop l i)
  simp only [map_add,map_mul,starRingEnd_self_apply,map_zero] at h
  have hg := (physical (hq l) (hr l) (ht l) (by simp) i).1
  unfold v at *
  linear_combination h + hg

private lemma phase_det_limit {t : ℕ → ℝ}
    (hp : ∀ m, Tendsto (fun n => phaseAt (t n) m) (u : Filter ℕ) (𝓝 (p m))) :
    Tendsto (fun n => characteristic T.a T.b T.c (t n)) (u : Filter ℕ)
      (𝓝 ((-p (-1) / 2 * (T.graph p).det).re)) := by
  have hd : Tendsto (fun n => (T.graph (phaseAt (t n))).det) (u : Filter ℕ) (𝓝 (T.graph p).det) := by
    simp only [Matrix.det_apply']
    apply tendsto_finsetSum
    intro τ _
    refine Tendsto.const_mul _ (tendsto_finsetProd _ ?_)
    intro i _
    simp only [Triangle.graph,Matrix.of_apply]
    split_ifs <;> first | exact tendsto_const_nhds | exact hp _
  refine (((hp (-1)).neg.div_const 2).mul hd).re.congr' (Eventually.of_forall fun n => ?_)
  have h (s) : -phaseAt s (-1) / 2 * (T.graph (phaseAt s)).det = characteristic T.a T.b T.c s := by
    rw [T.characteristic_det,phaseAt,mul_neg_one,neg_neg,cis_neg]
    linear_combination (characteristic T.a T.b T.c s:ℂ) * cis_mul s
  rw [h]; rfl

theorem Triangle.Spectrum.clusters (hs : T.Spectrum σ) :
    Clusters (freq T.L σ) (characteristic T.a T.b T.c) := by
  intro u t
  choose p _ hp using fun m => cis_limit u (fun n => -(t n * m))
  let q (x m) := p m * phaseAt x m
  let A x := T.graph (q x)
  let w x := -q x (-1) / 2
  have hq (x m) : Tendsto (fun n => phaseAt (t n + x) m) (u : Filter ℕ) (𝓝 (q x m)) := by
    simp only [phaseAt,add_mul,neg_add,cis_add]
    exact (hp m).mul_const _
  have hd (m) : ContDiff ℝ ∞ (fun x => q x m) := by
    apply contDiff_const.mul
    exact ((Complex.ofRealCLM.contDiff.comp ((contDiff_id.mul contDiff_const).neg)).mul
      contDiff_const).cexp
  have ha (i j) : ContDiff ℝ ∞ (fun x => A x i j) := by
    simp only [A,Triangle.graph,Matrix.of_apply]
    split_ifs <;> first | exact contDiff_const | exact hd _
  have hw : ContDiff ℝ ∞ w := (hd _).neg.div_const _
  refine ⟨fun x => (w x * (A x).det).re,Complex.reCLM.contDiff.comp (hw.mul (det_smooth ha)),
    fun x => phase_det_limit (hq x),fun j k x hj hl hu => ?_⟩
  have hx (l : Fin (k+1)) : Tendsto (fun n => freq T.L σ (j n+l) - (t n+x)) (u : Filter ℕ) (𝓝 0) := by
    have h : Tendsto (fun n => freq T.L σ (j n+l) - t n) (u : Filter ℕ) (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
        (fun _ => sub_le_sub (hs.increasing (Nat.le_add_right _ _)) le_rfl)
        (fun _ => sub_le_sub (hs.increasing (Nat.add_le_add_left l.is_le _)) le_rfl)
    simpa only [sub_self,sub_sub] using h.sub_const x
  obtain ⟨v,hv,hz⟩ := limiting_vectors hs k hj hx (hq x)
  exact weighted_det_zero ha hw hv hz (by simp)

end TriangleTrace
