module

public import TriangleTrace.Rays

/-! The two ways of traversing each open segment of the arclength
parameter. The path starts at C and visits A, B, C in that order. -/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Real
open scoped ComplexConjugate

namespace TriangleTrace

def forward : Ray → Bool := ![true,false,true,false,true,false]
def sense (i : Ray) : ℂ := if forward i then 1 else -1

@[simp] lemma forward_other (i) : forward (other i) = !forward i := by fin_cases i <;> rfl
@[simp] lemma forward_back (i) : forward (back i) = !forward i := by fin_cases i <;> rfl
@[simp] lemma sense_other (i) : sense (other i) = -sense i := by simp [sense]; cases forward i <;> simp
@[simp] lemma sense_back (i) : sense (back i) = -sense i := by simp [sense]; cases forward i <;> simp

namespace Triangle

variable (T : Triangle)

def lo : Ray → ℝ := ![T.mB,0,1-T.mA,T.mB,0,1-T.mA]
def hi : Ray → ℝ := ![1-T.mA,T.mB,1,1-T.mA,T.mB,1]
def arc (i : Ray) := Ioo (T.lo i) (T.hi i)
def alongRay (i : Ray) (s : ℝ) := if forward i then s-T.lo i else T.hi i-s
def vertexAt : Ray → ℂ := ![T.p,T.p,T.q,T.q,T.r,T.r]
def velocityAt : Ray → ℂ := ![T.vC,-T.vB,T.vA,-T.vC,T.vB,-T.vA]

@[simp] lemma vertex_other (i) : T.vertexAt (other i) = T.vertexAt i := by fin_cases i <;> rfl
@[simp] lemma velocity_back (i) : T.velocityAt (back i) = -T.velocityAt i := by
  fin_cases i <;> first | rfl | exact (neg_neg _).symm

lemma arc_length (i) : T.hi i - T.lo i = T.len i := by
  fin_cases i <;> first | exact T.full | exact sub_zero _ | exact sub_sub_cancel 1 _

lemma lo_hi (i) : T.lo i < T.hi i := sub_pos.mp (by rw [T.arc_length]; exact T.len_pos _)

lemma arc_sub (i) : T.arc i ⊆ Ioo 0 1 := by
  apply Ioo_subset_Ioo
  · fin_cases i <;> simp [lo] <;> linarith [T.mB_pos,T.mC_pos,T.full]
  fin_cases i <;> simp [hi] <;> linarith [T.mA_pos,T.mC_pos,T.full]

lemma len_le (i) : T.len i ≤ 1 := by
  fin_cases i <;> simp [len] <;> linarith [T.mA_pos,T.mB_pos,T.mC_pos,T.full]

lemma arc_le (i) : (volume : Measure ℝ).restrict (T.arc i) ≤ ds :=
  restrict_mono (T.arc_sub i) le_rfl

lemma along_cont (i) : Continuous (T.alongRay i) := by
  unfold alongRay; split_ifs <;> fun_prop

lemma along_mem {i s} (hs : s ∈ T.arc i) : T.alongRay i s ∈ Ioo 0 (T.len i) := by
  rw [← T.arc_length,alongRay]; split_ifs <;> constructor <;> linarith [hs.1,hs.2]

lemma along_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (i) (g : ℝ → E) :
    (∫ s in T.arc i, g (T.alongRay i s)) = ∫ x in (0:ℝ)..T.len i, g x := by
  rw [arc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (T.lo_hi i).le]
  unfold alongRay; split_ifs
  · rw [intervalIntegral.integral_comp_sub_right,sub_self,T.arc_length]
  rw [intervalIntegral.integral_comp_sub_left,sub_self,T.arc_length]

private lemma join {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    (volume : Measure ℝ).restrict (Ioo a c) = volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  simp only [restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← restrict_union (show Disjoint (Ioc a b) (Ioc b c) by
    exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc ha hb]

lemma arc_decomposition (i) : ds = volume.restrict (T.arc i) + volume.restrict (T.arc (other i)) +
    volume.restrict (T.arc (other (back i))) := by
  have he : ds = volume.restrict (T.arc 4) + volume.restrict (T.arc 0) + volume.restrict (T.arc 2) := by
    have hm : T.mB ≤ 1-T.mA := by linarith [T.full,T.mC_pos]
    exact (join (T.mB_pos.le.trans hm) (sub_le_self _ T.mA_pos.le)).trans
      (congrArg (· + volume.restrict (Ioo (1-T.mA) 1)) (join T.mB_pos.le hm))
  rw [he]
  fin_cases i <;> simp [arc,lo,hi,other,back] <;> ac_rfl

lemma vertex_back (i) : T.vertexAt (back i) = T.vertexAt i + T.len i * T.velocityAt i := by
  have h₁ : (T.mA : ℂ) * T.vA = T.r - T.q := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr T.mA_pos.ne')
  have h₂ : (T.mB : ℂ) * T.vB = T.p - T.r := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr T.mB_pos.ne')
  have h₃ : (T.mC : ℂ) * T.vC = T.q - T.p := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr T.mC_pos.ne')
  fin_cases i <;> simp [vertexAt,velocityAt,back,len,h₁,h₂,h₃]

lemma arc_path (i) {s} (hs : s ∈ T.arc i) :
    T.path s = T.vertexAt i + T.alongRay i s * T.velocityAt i ∧ T.tangent s = sense i * T.velocityAt i := by
  have f (j) (hj : forward j = true) (hs : s ∈ T.arc j) :
      T.path s = T.vertexAt j + T.alongRay j s * T.velocityAt j ∧ T.tangent s = T.velocityAt j := by
    have h : T.mB < 1-T.mA := by linarith [T.full,T.mC_pos]
    fin_cases j <;> simp [forward] at hj
    · change s ∈ Ioo T.mB (1-T.mA) at hs
      simp [path,tangent,not_lt.mpr hs.1.le,hs.2,vertexAt,alongRay,velocityAt,lo,forward,Complex.real_smul]
    · change s ∈ Ioo (1-T.mA) 1 at hs
      have he : T.r = T.q + T.mA*T.vA := T.vertex_back 2
      simp [path,tangent,not_lt.mpr (h.trans hs.1).le,not_lt.mpr hs.1.le,vertexAt,alongRay,
        velocityAt,lo,forward,Complex.real_smul]
      rw [he]; ring
    · change s ∈ Ioo (0:ℝ) T.mB at hs
      simp [path,tangent,hs.2,vertexAt,alongRay,velocityAt,lo,forward,Complex.real_smul]
  by_cases hi : forward i = true
  · simpa [sense,hi] using f i hi hs
  have hl : T.lo (back i) = T.lo i := by fin_cases i <;> rfl
  have hr : T.hi (back i) = T.hi i := by fin_cases i <;> rfl
  have h := f (back i) (by simp [hi]) (by simpa [arc,hl,hr] using hs)
  simp only [T.vertex_back i,T.velocity_back,alongRay, sense,forward_back,hl,hi, Bool.not_false,
    Bool.false_eq_true, ite_true,ite_false,← T.arc_length,Complex.ofReal_sub] at h ⊢
  constructor
  · rw [h.1]; ring
  rw [h.2]; ring

lemma velocity_ne (i) : T.velocityAt i ≠ 0 := by
  have h : ‖T.velocityAt i‖ = T.L := by
    fin_cases i <;> simp [velocityAt, T.vA_dir,T.vB_dir,T.vC_norm,SC.ray_norm]
  exact norm_pos_iff.mp (h.symm ▸ T.pos)

lemma velocity_other (i) : T.velocityAt (other i) = T.velocityAt i *
    (if forward i then T.turnQ i else conj (T.turnQ i)) := by
  have pos (j) (hj : forward j = true) : T.velocityAt (other j) = T.velocityAt j * T.turnQ j := by
    have he (a : ℝ) : ray a = -cis (π*a) := by simp [ray,cis,Complex.exp_mul_I]
    fin_cases j <;> simp [forward] at hj
    · change -T.vB = T.vC * cis (π*T.a)
      rw [T.vB_dir, he, mul_neg, neg_neg]
    · change -T.vC = T.vA * cis (π*T.b)
      rw [T.vA_dir, he, map_neg, mul_assoc, neg_mul, mul_comm (conj _), cis_mul, mul_neg, mul_one]
    change -T.vA = T.vB * cis (π*T.c)
    rw [T.vA_dir,T.vB_dir,he,he,map_neg,mul_assoc,neg_mul,← cis_add,
      show π*T.a + π*T.c = π-π*T.b by linear_combination π*T.angles.sum,cis_pi_sub]
    ring
  split_ifs with h
  · exact pos i h
  have he := pos (other i) (by simp [h])
  rw [other_other,T.turnQ_other] at he
  rw [he,mul_assoc,turnQ,cis_mul,mul_one]

lemma velocity_far (i) : T.velocityAt (other (back i)) = T.velocityAt i *
    (if forward i then T.farQ i else conj (T.farQ i)) := by
  rw [T.velocity_other,T.velocity_back,forward_back,farQ]
  cases forward i <;> simp

end Triangle
end TriangleTrace
