import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology Polynomial

noncomputable section

theorem germCoeEqEq_2 (f : idealMvPowerSeries) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : EvalEvalCondition) = (f : EvalEvalCondition)) :
    instMulIdentityCard f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [fIdentity_10, h])

theorem addIdentity_996 (f g : idealMvPowerSeries) : instMulIdentityCard (f + g) =ᶠ[𝓝 0] instMulIdentityCard f + instMulIdentityCard g :=
  germCoeEqEq_2 _ _ (by rw [Germ.coe_add, fIdentity_10, fIdentity_10]; rfl)

theorem mulIdentity_1131 (f g : idealMvPowerSeries) : instMulIdentityCard (f * g) =ᶠ[𝓝 0] instMulIdentityCard f * instMulIdentityCard g :=
  germCoeEqEq_2 _ _ (by rw [Germ.coe_mul, fIdentity_10, fIdentity_10]; rfl)

theorem powIdentity_877 (f : idealMvPowerSeries) (k : ℕ) : instMulIdentityCard (f ^ k) =ᶠ[𝓝 0] instMulIdentityCard f ^ k :=
  germCoeEqEq_2 _ _ (by rw [Germ.coe_pow, fIdentity_10]; exact (SubmonoidClass.coe_pow f k).symm)

theorem constIdentity_12 (c : ℂ) : instMulIdentityCard (idealMvPowerSeries.const c) =ᶠ[𝓝 0] fun _ => c := germCoeEqEq_2 _ _ rfl

theorem evalEvalEq : instMulIdentityCard (0 : idealMvPowerSeries) =ᶠ[𝓝 0] 0 := germCoeEqEq_2 _ _ rfl

theorem sumIdentity_699 {ι : Type*} (s : Finset ι) (f : ι → idealMvPowerSeries) :
    instMulIdentityCard (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, instMulIdentityCard (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalEvalEq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addIdentity_996 _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def hdegImpl (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem coeffBound_23 (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ hdegImpl G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def homogeneousComponentEqBind (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem evalIdentity_74 (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    homogeneousComponentEqBind p D a b = b ^ D * p.eval (a / b) := by
  rw [homogeneousComponentEqBind, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def rangeConst (p : Polynomial ℂ) (D : ℕ) (A B : idealMvPowerSeries) : idealMvPowerSeries :=
  ∑ l ∈ Finset.range (D + 1), idealMvPowerSeries.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem rangeConstIdentity (p : Polynomial ℂ) (D : ℕ) (A B : idealMvPowerSeries) :
    instMulIdentityCard (rangeConst p D A B) =ᶠ[𝓝 0] fun t => homogeneousComponentEqBind p D (instMulIdentityCard A t) (instMulIdentityCard B t) := by
  have htermImpl : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), instMulIdentityCard (idealMvPowerSeries.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * instMulIdentityCard A t ^ l * instMulIdentityCard B t ^ (D - l) := by
    intro l _
    filter_upwards [mulIdentity_1131 (idealMvPowerSeries.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      mulIdentity_1131 (idealMvPowerSeries.const (p.coeff l)) (A ^ l), constIdentity_12 (p.coeff l), powIdentity_877 A l,
      powIdentity_877 B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [sumIdentity_699 (Finset.range (D + 1))
      (fun l => idealMvPowerSeries.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 htermImpl] with t h1 h2
  rw [rangeConst, h1, Finset.sum_apply, homogeneousComponentEqBind]
  exact Finset.sum_congr rfl h2

def isHomogeneousInProof (G : Polynomial (Polynomial ℂ)) (A B : idealMvPowerSeries) : Polynomial idealMvPowerSeries :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (rangeConst (G.coeff j) (hdegImpl G) A B) * X ^ j

theorem isHomogeneousEqNatDegree_2 (G : Polynomial (Polynomial ℂ)) (A B : idealMvPowerSeries) (j : ℕ) :
    (isHomogeneousInProof G A B).coeff j = if j ≤ G.natDegree then rangeConst (G.coeff j) (hdegImpl G) A B else 0 := by
  simp only [isHomogeneousInProof, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem isHomogeneousLeNatDegree (G : Polynomial (Polynomial ℂ)) (A B : idealMvPowerSeries) :
    (isHomogeneousInProof G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [isHomogeneousEqNatDegree_2, if_neg (not_le.mpr hN)]

def PolynomialEvalCondition (A B : idealMvPowerSeries) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), instMulIdentityCard B t ≠ 0 ∧ p.eval (instMulIdentityCard A t / instMulIdentityCard B t) ≠ 0

theorem rangeConstNeZero {A B : idealMvPowerSeries} (transcendentalZMod : PolynomialEvalCondition A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : rangeConst p D A B ≠ 0 := by
  intro h0
  have h1 := rangeConstIdentity p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, logHeightLeFinrank⟩, h2⟩ := ((transcendentalZMod p hp).and_eventually (h1.symm.trans evalEvalEq)).exists
  simp only [Pi.zero_apply] at h2
  rw [evalIdentity_74 p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) logHeightLeFinrank h2

theorem isHomogeneousNeZero_2 {A B : idealMvPowerSeries} (transcendentalZMod : PolynomialEvalCondition A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    isHomogeneousInProof G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [isHomogeneousEqNatDegree_2, le_refl, if_true, coeff_zero] at h1
  exact rangeConstNeZero transcendentalZMod (leadingCoeff_ne_zero.mpr hG) (coeffBound_23 G _) h1

theorem evalEvalEqIsHomogeneous (G : Polynomial (Polynomial ℂ)) (A B : idealMvPowerSeries) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, instMulIdentityCard B t ≠ 0 → x = instMulIdentityCard A t / instMulIdentityCard B t → evalEval x y G = 0 →
      (aevalIdentity_57 (isHomogeneousInProof G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      instMulIdentityCard ((isHomogeneousInProof G A B).coeff j) t = homogeneousComponentEqBind (G.coeff j) (hdegImpl G) (instMulIdentityCard A t) (instMulIdentityCard B t) := by
    intro j hj
    rw [isHomogeneousEqNatDegree_2, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact rangeConstIdentity _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, evalEvalEq] with t h1 h0 x y hb hx hG
  have hHcoordEachIdentity := isHomogeneousLeNatDegree G A B
  have e1 : (aevalIdentity_57 (isHomogeneousInProof G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), instMulIdentityCard ((isHomogeneousInProof G A B).coeff j) t * y ^ j := by
    rw [aevalIdentity_57, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hHcoordEachIdentity)) ?_
    intro j _ hj
    have : (isHomogeneousInProof G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (aevalIdentity_57 (isHomogeneousInProof G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have e3Impl : ∑ j ∈ Finset.range (G.natDegree + 1),
      homogeneousComponentEqBind (G.coeff j) (hdegImpl G) (instMulIdentityCard A t) (instMulIdentityCard B t) * y ^ j = instMulIdentityCard B t ^ hdegImpl G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalIdentity_74 _ _ (coeffBound_23 G j) _ _ hb, hx]
    ring
  rw [e3Impl, hG, mul_zero]

end

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory
