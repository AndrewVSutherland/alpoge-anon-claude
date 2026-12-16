import P.DiophantineApplications.TwoAdicResidueFields.ConsValValuationSubring
import P.DiophantineApplications.TwoAdicResidueFields.SeventhPowerLevelAndCompletion

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven TwoAdicEighthPowers

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {S : DualNumberInProof 2 K F D} {f g : F}
theorem submoduleIdentity_74 (a : f ∈ S.finsuppStrictBound.valuationSubring) (b : g ∈ S.finsuppStrictBound.valuationSubring) : submoduleInProof_2 S (f + g) = submoduleInProof_2 S f + submoduleInProof_2 S g := submoduleIdentity_15 a b
theorem submoduleIdentity_105 (a : f ∈ S.finsuppStrictBound.valuationSubring) (b : g ∈ S.finsuppStrictBound.valuationSubring) : submoduleInProof_2 S (f - g) = submoduleInProof_2 S f - submoduleInProof_2 S g := submoduleIdentity_22 a b
theorem smulApplyMulSmulCommEq (a : f ∈ S.finsuppStrictBound.valuationSubring) (b : g ∈ S.finsuppStrictBound.valuationSubring) : submoduleInProof_2 S (f * g) = submoduleInProof_2 S f * submoduleInProof_2 S g := submoduleIdentity_6 a b
theorem submoduleMatrix_63 (a : f ∈ S.finsuppStrictBound.valuationSubring) (n : ℕ) : submoduleInProof_2 S (f ^ n) = submoduleInProof_2 S f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, submoduleEqW]
  | succ n ih => rw [pow_succ, pow_succ, smulApplyMulSmulCommEq (pow_mem a n) a, ih]
theorem submoduleEqZero_12 : submoduleInProof_2 S 2 = 0 := submoduleEqZero_8 normBoundInProof_5
theorem submoduleEqZero_3 : submoduleInProof_2 S 0 = 0 := submoduleEqZero_8 (by simp)
theorem trdegBound_3 : (2 : ZetaCarrier S) = 0 := by
  rw [← one_add_one_eq_two, ← submoduleEqW, ← submoduleIdentity_74 (one_mem _) (one_mem _), one_add_one_eq_two, submoduleEqZero_12]
theorem evalMemPow {w : Valuation F Γ} (a : w (f ^ 2) ≤ 1) : f ∈ w.valuationSubring :=
  (pow_le_one_iff_of_nonneg (a := w f) zero_le' two_ne_zero).1 ((map_pow _ _ _).symm.trans_le a)
variable [CharZero F] {δ q : F → F} (ap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound δ) (fr : BoundMaxOfFnData S.finsuppStrictBound δ q)
omit [CharZero F] in
include fr in
theorem valuationSubringMembership_2 (a : f ∈ S.finsuppStrictBound.valuationSubring) : q f ∈ S.finsuppStrictBound.valuationSubring := (fr.bound f).trans (pow_le_one' a 2)
include ap fr
theorem addEqSubmodule (a : f ∈ S.finsuppStrictBound.valuationSubring) (b : g ∈ S.finsuppStrictBound.valuationSubring) : ∃ r ∈ S.finsuppStrictBound.valuationSubring,
    δ (f + g) = δ f + δ g + 2 * r ∧ submoduleInProof_2 S r ^ 2 = submoduleInProof_2 S (q (f + g)) + submoduleInProof_2 S (q f) + submoduleInProof_2 S (q g) + submoduleInProof_2 S f * submoduleInProof_2 S g := by
  obtain ⟨r, hr, e⟩ := addEqG ap (z := 1) (a.trans_eq S.finsuppStrictBound.map_one.symm) (b.trans_eq S.finsuppStrictBound.map_one.symm)
  have h := submoduleEqZero_8 ((fr.add f g).trans_lt (mul_lt_one_of_lt_of_le normBoundInProof_5 (pow_le_one' (max_le a b) 2)))
  have := valuationSubringMembership_2 fr a; have := valuationSubringMembership_2 fr b; have := valuationSubringMembership_2 fr (add_mem a b)
  rw [show (δ (f + g) - δ f - δ g) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at h
  exact ⟨r, hr, by linear_combination e, by c2 (trdegBound_3 (S := S)), h⟩
theorem mulEqSubmodule (a : f ∈ S.finsuppStrictBound.valuationSubring) (b : g ∈ S.finsuppStrictBound.valuationSubring) : ∃ r ∈ S.finsuppStrictBound.valuationSubring,
    δ (f * g) = f * δ g + g * δ f + 2 * r ∧
      submoduleInProof_2 S r ^ 2 = submoduleInProof_2 S (q (f * g)) + submoduleInProof_2 S f ^ 2 * submoduleInProof_2 S (q g) + submoduleInProof_2 S g ^ 2 * submoduleInProof_2 S (q f) := by
  obtain ⟨r, hr, e⟩ : ∃ r ∈ S.finsuppStrictBound.valuationSubring, δ (f * g) = f * δ g + g * δ f + 2 * r := by
    obtain ⟨r, hr, e⟩ := totalDegreeEqAeval_4 ap f g
    exact ⟨f * g * r, by vr, by linear_combination e⟩
  have h := submoduleEqZero_8 ((fr.mul f g).trans_lt (mul_lt_one_of_lt_of_le normBoundInProof_5 (pow_le_one' (mul_le_one' a b) 2)))
  have := valuationSubringMembership_2 fr a; have := valuationSubringMembership_2 fr b; have := valuationSubringMembership_2 fr (mul_mem a b)
  rw [show (δ (f * g) - f * δ g - g * δ f) / 2 = r by linear_combination e / 2] at h
  simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at h
  exact ⟨r, hr, e, by c2 (trdegBound_3 (S := S)), h⟩
theorem mulEqSubmodule_4 {s t n k : F} (a : g ∈ S.finsuppStrictBound.valuationSubring) (b : t ∈ S.finsuppStrictBound.valuationSubring)
    (c : k ∈ S.finsuppStrictBound.valuationSubring) (hs : s * s = t) (hk : 2 * s * δ s = n + 2 * k) : ∃ r ∈ S.finsuppStrictBound.valuationSubring,
    δ (g * t) = g * n + t * δ g + 2 * r ∧
      submoduleInProof_2 S r ^ 2 = submoduleInProof_2 S (q (g * t)) + submoduleInProof_2 S t ^ 2 * submoduleInProof_2 S (q g) + submoduleInProof_2 S g ^ 2 * submoduleInProof_2 S k ^ 2 := by
  have overSpec_2 : s ∈ S.finsuppStrictBound.valuationSubring := evalMemPow (by rw [pow_two, hs]; exact b)
  obtain ⟨r, hr, e1, e2⟩ := mulEqSubmodule ap fr a b
  obtain ⟨r', hr', e3Impl, e4⟩ := mulEqSubmodule ap fr overSpec_2 overSpec_2
  rw [hs] at e3Impl e4
  refine ⟨r + g * (k + r'), by vr, by linear_combination e1 + g * e3Impl + g * hk, ?_⟩
  simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW]
  c2 (trdegBound_3 (S := S)), e2 + submoduleInProof_2 S g ^ 2 * e4
variable {u θ η s k : Fin 4 → F} (h : Pt E u θ η S.finsuppStrictBound 1) (hz : S.finsuppStrictBound (1 ^ 7 * ZcImpl E u θ) ≤ S.finsuppStrictBound 8)
  (hs : ∀ i, s i * s i = θ i - θ 3 ∧ 2 * s i * δ (s i) = η i - η 3 + 2 * k i ∧ k i ∈ S.finsuppStrictBound.valuationSubring)
  (hH : S.finsuppStrictBound (natDegreeIdentity E δ q (germFilter u 0) (germFilter u 1)) < 1 ∧ S.finsuppStrictBound (natDegreeIdentity E δ q (germFilter u 1) (germFilter u 2)) < 1)
omit ap fr [CharZero F] in
include h in
theorem sumEqSubmodule : (∀ i, S.finsuppStrictBound (germFilter u i) = 1) ∧ ∀ i, i ≠ 3 → S.finsuppStrictBound (psImpl E u θ i 3) ≤ S.finsuppStrictBound 2 ∧ S.finsuppStrictBound (subringIdentityColIdentity E u i 3) = 1 ∧
    submoduleInProof_2 S (subringIdentityColIdentity E u i 3) = submoduleInProof_2 S (θ i - θ 3) := by
  refine ⟨castAddEqV (by simpa using h.mvPolynomialInProof_10) h.g1 h.g2 (by simp [germFilter, h.ne]), fun i hi => ?_⟩
  have a : S.finsuppStrictBound (psImpl E u θ i 3) ≤ S.finsuppStrictBound 2 := castAddEqV (P := fun i => S.finsuppStrictBound (psImpl E u θ i 3) ≤ S.finsuppStrictBound 2) (by simpa using h.valuationBound_7)
    h.p1 h.p2 (by simp [psImpl, subringIdentityColIdentity]) i
  have b := oneIdentity_53 h.two (h.un i 3 hi) a
  exact ⟨a, b, (submoduleIffToR b.le (h.un i 3 hi).le).2 (a.trans_lt h.two)⟩
omit ap in
include h in
theorem submoduleSubfieldEqSubmodule {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (H : S.finsuppStrictBound (natDegreeIdentity E δ q (germFilter u i) (germFilter u j)) < 1) :
    ∃ r ∈ S.finsuppStrictBound.valuationSubring, submoduleSubfield E u θ η δ i * subringIdentityColIdentity E u j 3 - submoduleSubfield E u θ η δ j * subringIdentityColIdentity E u i 3 = 2 * r ∧
      submoduleInProof_2 S r ^ 2 = submoduleInProof_2 S (q (germFilter u i) * (germFilter u i)⁻¹ ^ 2) * submoduleInProof_2 S (θ j - θ 3) ^ 2 +
        submoduleInProof_2 S (q (germFilter u j) * (germFilter u j)⁻¹ ^ 2) * submoduleInProof_2 S (θ i - θ 3) ^ 2 + submoduleInProof_2 S (θ i - θ 3) * submoduleInProof_2 S (θ j - θ 3) := by
  obtain ⟨u1, primrecGtUnpair⟩ := sumEqSubmodule h
  have a : ∀ i, q (germFilter u i) * (germFilter u i)⁻¹ ^ 2 ∈ S.finsuppStrictBound.valuationSubring := fun i =>
    mul_mem (valuationSubringMembership_2 fr (u1 i).le) (pow_mem (subsemiringDepEqMul (u1 i)) 2)
  have a1 := a i
  have a2 := a j
  have b1Impl : subringIdentityColIdentity E u i 3 ∈ S.finsuppStrictBound.valuationSubring := (primrecGtUnpair i hi).2.1.le
  have b2Impl : subringIdentityColIdentity E u j 3 ∈ S.finsuppStrictBound.valuationSubring := (primrecGtUnpair j hj).2.1.le
  rw [natDegreeIdentity, h.toDt.existsIsIntegralStar, h.toDt.existsIsIntegralStar, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow] at H
  rw [← (primrecGtUnpair i hi).2.2, ← (primrecGtUnpair j hj).2.2]
  generalize q (germFilter u i) * (germFilter u i)⁻¹ ^ 2 = x at *
  generalize q (germFilter u j) * (germFilter u j)⁻¹ ^ 2 = y at *
  have hOMembership_6 : jjImpl E δ (germFilter u i) (germFilter u j) ∈ S.finsuppStrictBound.valuationSubring := evalMemPow (by
    exact (congrArg S.finsuppStrictBound (by ring)).trans_le (S.finsuppStrictBound.map_sub_le H.le
      (show x * subringIdentityColIdentity E u j 3 ^ 2 + y * subringIdentityColIdentity E u i 3 ^ 2 + subringIdentityColIdentity E u i 3 * subringIdentityColIdentity E u j 3 ∈ S.finsuppStrictBound.valuationSubring by vr)))
  have H' := submoduleEqZero_8 H
  simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at H'
  refine ⟨_, hOMembership_6, ?_, by c2 (trdegBound_3 (S := S)), H'⟩
  have := h.toDt.g0Impl i; have := h.toDt.g0Impl j
  simp only [jjImpl, symbol, submoduleSubfield, h.toDt.AevalCondition_6]
  generalize submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u = ρ
  field_simp; ring
include h hz hs
theorem mvPolynomialEqAeval_4 : ∃ r ∈ S.finsuppStrictBound.valuationSubring, germFilter u 0 * submoduleInProof_19 E u θ η δ * (subalgebraInProof_6 E u)⁻¹ +
    subringIdentityColIdentity E u 0 3 * germFilter u 0 * submoduleSubfield E u θ η δ 0 + subringIdentityColIdentity E u 1 3 * germFilter u 1 * submoduleSubfield E u θ η δ 1 + subringIdentityColIdentity E u 2 3 * germFilter u 2 * submoduleSubfield E u θ η δ 2 = 2 * r ∧
    submoduleInProof_2 S r ^ 2 = submoduleInProof_2 S (germFilter u 0) * submoduleInProof_2 S (θ 0 - θ 3) * (submoduleInProof_2 S (germFilter u 1) * submoduleInProof_2 S (θ 1 - θ 3)) +
      (submoduleInProof_2 S (germFilter u 0) * submoduleInProof_2 S (θ 0 - θ 3) + submoduleInProof_2 S (germFilter u 1) * submoduleInProof_2 S (θ 1 - θ 3)) * (submoduleInProof_2 S (germFilter u 2) * submoduleInProof_2 S (θ 2 - θ 3)) +
      submoduleInProof_2 S (θ 0 - θ 3) ^ 2 * submoduleInProof_2 S (q (germFilter u 0)) + submoduleInProof_2 S (θ 1 - θ 3) ^ 2 * submoduleInProof_2 S (q (germFilter u 1)) +
      submoduleInProof_2 S (θ 2 - θ 3) ^ 2 * submoduleInProof_2 S (q (germFilter u 2)) + submoduleInProof_2 S (germFilter u 0) ^ 2 * submoduleInProof_2 S (k 0) ^ 2 + submoduleInProof_2 S (germFilter u 1) ^ 2 * submoduleInProof_2 S (k 1) ^ 2 +
      submoduleInProof_2 S (germFilter u 2) ^ 2 * submoduleInProof_2 S (k 2) ^ 2 := by
  obtain ⟨u1, primrecGtUnpair⟩ := sumEqSubmodule h
  have g0Impl : germFilter u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1 : germFilter u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2 : germFilter u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have t0 : θ 0 - θ 3 ∈ S.finsuppStrictBound.valuationSubring := (h.un 0 3 (by decide)).le
  have t1 : θ 1 - θ 3 ∈ S.finsuppStrictBound.valuationSubring := (h.un 1 3 (by decide)).le
  have t2 : θ 2 - θ 3 ∈ S.finsuppStrictBound.valuationSubring := (h.un 2 3 (by decide)).le
  obtain ⟨tendstoGtAtTop, _, a0, b0Impl⟩ := mulEqSubmodule_4 ap fr g0Impl t0 (hs 0).2.2 (hs 0).1 (hs 0).2.1
  obtain ⟨r1, _, a1, b1Impl⟩ := mulEqSubmodule_4 ap fr g1 t1 (hs 1).2.2 (hs 1).1 (hs 1).2.1
  obtain ⟨r2, _, a2, b2Impl⟩ := mulEqSubmodule_4 ap fr g2 t2 (hs 2).2.2 (hs 2).1 (hs 2).2.1
  obtain ⟨addBound, _, a3, b3Impl⟩ := addEqSubmodule ap fr (mul_mem g0Impl t0) (mul_mem g1 t1)
  obtain ⟨zMod_4, _, a4Impl, b4Impl⟩ := addEqSubmodule ap fr (add_mem (mul_mem g0Impl t0) (mul_mem g1 t1)) (mul_mem g2 t2)
  have p : ∀ i, i ≠ 3 → S.finsuppStrictBound (germFilter u i * psImpl E u θ i 3) ≤ S.finsuppStrictBound 2 ∧ ∃ r ∈ S.finsuppStrictBound.valuationSubring, δ (germFilter u i * psImpl E u θ i 3) =
      germFilter u i * δ (psImpl E u θ i 3) + psImpl E u θ i 3 * δ (germFilter u i) + 4 * r := fun i hi => by
    have c : S.finsuppStrictBound (germFilter u i * psImpl E u θ i 3) ≤ S.finsuppStrictBound 2 := by rw [map_mul, u1, one_mul]; exact (primrecGtUnpair i hi).1
    obtain ⟨r, hr, e⟩ := totalDegreeEqAeval_4 ap (germFilter u i) (psImpl E u θ i 3)
    obtain ⟨r', hr', e'⟩ := polynomialDvdP c
    exact ⟨c, r' * r, mul_mem hr' hr, by linear_combination e + 2 * r * e'⟩
  obtain ⟨p0, s0, _, c0⟩ := p 0 (by decide)
  obtain ⟨p1, s1, _, c1⟩ := p 1 (by decide)
  obtain ⟨p2, s2, _, hAddEqBy⟩ := p 2 (by decide)
  have p3Impl := S.finsuppStrictBound.map_add_le p0 p1
  have primrecGtPair := S.finsuppStrictBound.map_add_le p3Impl p2
  have subringInProof_22 : S.finsuppStrictBound (adjugateEqDet E u) ≤ S.finsuppStrictBound 2 := by simpa using h.subringInProof_22
  obtain ⟨s3Impl, _, c3Impl⟩ := addEqG ap p0 p1
  obtain ⟨s4Impl, _, ofNatCond⟩ := addEqG ap p3Impl p2
  obtain ⟨cardGt, _, ofNatCond_2⟩ := totalDegreeLeP ap primrecGtPair
  obtain ⟨synthInstanceCheckSynthOrder, _, dvdRflAlg⟩ := addEqG ap subringInProof_22 h.p1
  obtain ⟨valuationSubringMembership, _, dvdRflMk⟩ := totalDegreeLeMax ap (S.finsuppStrictBound.map_add_le subringInProof_22 h.p1) h.p2
  rw [← h.toDt.addIdentity_62] at dvdRflMk
  have hDLeG : -(germFilter u 0 * psImpl E u θ 0 3 + germFilter u 1 * psImpl E u θ 1 3 + germFilter u 2 * psImpl E u θ 2 3) =
      germFilter u 0 * (θ 0 - θ 3) + germFilter u 1 * (θ 1 - θ 3) + germFilter u 2 * (θ 2 - θ 3) := by
    simp only [psImpl]; linear_combination -h.toDt.residueIffSub
  rw [← Valuation.map_neg, hDLeG] at primrecGtPair
  rw [hDLeG] at ofNatCond_2
  rw [submoduleEqZero_8 ((fr.bound _).trans_lt (pow_lt_one₀ zero_le' (primrecGtPair.trans_lt h.two) two_ne_zero))] at b4Impl
  have M0 : subalgebraInProof_6 E u ≠ 0 := fun z => by simpa [z] using h.M1Impl hz
  refine ⟨2 * (cardGt - s4Impl - s3Impl - s0 - s1 - s2 - germFilter u 0 * (synthInstanceCheckSynthOrder + valuationSubringMembership)) - (tendstoGtAtTop + r1 + r2 + addBound + zMod_4), by vr, ?_, ?_⟩
  · have e : germFilter u 0 * (δ (adjugateEqDet E u) + morSubalgebraEndGt E u θ η δ 1 3 - morSubalgebraEndGt E u θ η δ 2 3) + germFilter u 1 * morSubalgebraEndGt E u θ η δ 1 3 +
        germFilter u 2 * morSubalgebraEndGt E u θ η δ 2 3 + subringIdentityColIdentity E u 0 3 * δ (germFilter u 0) + subringIdentityColIdentity E u 1 3 * δ (germFilter u 1) + subringIdentityColIdentity E u 2 3 * δ (germFilter u 2) =
        2 * (2 * (cardGt - s4Impl - s3Impl - s0 - s1 - s2 - germFilter u 0 * (synthInstanceCheckSynthOrder + valuationSubringMembership)) - (tendstoGtAtTop + r1 + r2 + addBound + zMod_4)) := by
      have o : ∀ i, subringIdentityColIdentity E u i 3 = psImpl E u θ i 3 + (θ i - θ 3) := fun i => by rw [psImpl]; ring
      simp only [morSubalgebraEndGt, o]
      linear_combination ofNatCond_2 - ofNatCond - c3Impl - c0 - c1 - hAddEqBy - germFilter u 0 * (dvdRflAlg + dvdRflMk + h.etaleLam) - (a0 + a1 + a2 + a3 + a4Impl)
    have singleIdentity : ∀ i, germFilter u i * submoduleSubfield E u θ η δ i = δ (germFilter u i) - submoduleSubfieldGermFilter E u θ η δ * (subalgebraInProof_6 E u)⁻¹ * subringIdentityColIdentity E u i 3 * germFilter u i := fun i => by
      have := h.toDt.g0Impl i
      rw [submoduleSubfield]; field_simp
    have eL : subalgebraInProof_6 E u * (germFilter u 0 * (δ (adjugateEqDet E u) + morSubalgebraEndGt E u θ η δ 1 3 - morSubalgebraEndGt E u θ η δ 2 3) + germFilter u 1 * morSubalgebraEndGt E u θ η δ 1 3 +
        germFilter u 2 * morSubalgebraEndGt E u θ η δ 2 3) = germFilter u 0 * submoduleInProof_19 E u θ η δ - submoduleSubfieldGermFilter E u θ η δ *
        (germFilter u 0 * subringIdentityColIdentity E u 0 3 ^ 2 + germFilter u 1 * subringIdentityColIdentity E u 1 3 ^ 2 + germFilter u 2 * subringIdentityColIdentity E u 2 3 ^ 2) := by
      rw [submoduleInProof_19]
      generalize δ (adjugateEqDet E u) = dg
      simp only [submoduleSubfieldGermFilter, subalgebraInProof_6, colIdentity, adjugateEqDet, map_add, map_sub]
      linear_combination (subringIdentityColIdentity E u 1 3 * morSubalgebraEndGt E u θ η δ 2 3 - subringIdentityColIdentity E u 2 3 * morSubalgebraEndGt E u θ η δ 1 3) * h.toDt.rangeInclusionGen +
        (morSubalgebraEndGt E u θ η δ 1 3 * E (subringIdentityColIdentity E u 2 3) - morSubalgebraEndGt E u θ η δ 2 3 * E (subringIdentityColIdentity E u 1 3)) * h.toDt.residueIffSub
    linear_combination e + subringIdentityColIdentity E u 0 3 * singleIdentity 0 + subringIdentityColIdentity E u 1 3 * singleIdentity 1 + subringIdentityColIdentity E u 2 3 * singleIdentity 2 - (subalgebraInProof_6 E u)⁻¹ * eL +
      (germFilter u 0 * (δ (adjugateEqDet E u) + morSubalgebraEndGt E u θ η δ 1 3 - morSubalgebraEndGt E u θ η δ 2 3) + germFilter u 1 * morSubalgebraEndGt E u θ η δ 1 3 +
        germFilter u 2 * morSubalgebraEndGt E u θ η δ 2 3) * mul_inv_cancel₀ M0
  · generalize θ 0 - θ 3 = x0, θ 1 - θ 3 = x1, θ 2 - θ 3 = x2Impl at *
    simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at b3Impl b4Impl ⊢
    c2 (trdegBound_3 (S := S)), b0Impl + b1Impl + b2Impl + b3Impl + b4Impl
omit ap fr hz hs [CharZero F] in
theorem aevalNeIdeal : ∃ z, submoduleInProof_2 S (θ 0 - θ 3) = submoduleInProof_2 S (θ 1 - θ 3) + submoduleInProof_2 S (θ 2 - θ 3) ∧
    ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 ∧ submoduleInProof_2 S (germFilter u i) = 1 + submoduleInProof_2 S (θ i - θ 3) * z := by
  obtain ⟨u1, primrecGtUnpair⟩ := sumEqSubmodule h
  have two := trdegBound_3 (S := S)
  have n : ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 := fun i hi z => ((submoduleEqZero (h.un i 3 hi).le).1 z).ne (h.un i 3 hi)
  have g0Impl : germFilter u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1 : germFilter u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2 : germFilter u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have starIdentitySubEqAddNeg : subringIdentityColIdentity E u 0 3 ∈ S.finsuppStrictBound.valuationSubring := (primrecGtUnpair 0 (by decide)).2.1.le
  have oneMemPow : subringIdentityColIdentity E u 1 3 ∈ S.finsuppStrictBound.valuationSubring := h.hasDerivAtGtAeval.le
  have powBoundInProof : subringIdentityColIdentity E u 2 3 ∈ S.finsuppStrictBound.valuationSubring := h.b1Impl.le
  have a0 := congrArg (submoduleInProof_2 S) h.toDt.tendstoGtAtTop
  have a1 := congrArg (submoduleInProof_2 S) h.toDt.residueIffSub
  have a2 := submoduleIdentity_22 (h.un 1 3 (by decide)).le (h.un 2 3 (by decide)).le
  rw [show θ 1 - θ 3 - (θ 2 - θ 3) = θ 0 - θ 3 by linear_combination -h.polynomialMvPolynomial] at a2
  simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at a0 a1
  rw [(primrecGtUnpair 0 (by decide)).2.2, (primrecGtUnpair 1 (by decide)).2.2, (primrecGtUnpair 2 (by decide)).2.2] at a1
  obtain ⟨z, hz⟩ : ∃ z, submoduleInProof_2 S (germFilter u 1) = 1 + submoduleInProof_2 S (θ 1 - θ 3) * z :=
    ⟨(submoduleInProof_2 S (germFilter u 1) - 1) / submoduleInProof_2 S (θ 1 - θ 3), by rw [mul_div_cancel₀ _ (n 1 (by decide))]; ring⟩
  have e2 : submoduleInProof_2 S (germFilter u 2) = 1 + submoduleInProof_2 S (θ 2 - θ 3) * z := mul_left_cancel₀ (n 1 (by decide)) (by
    c2 two, a1 + submoduleInProof_2 S (germFilter u 0) * a2 + (submoduleInProof_2 S (θ 1 - θ 3) + submoduleInProof_2 S (θ 2 - θ 3)) * a0 + submoduleInProof_2 S (θ 2 - θ 3) * hz)
  exact ⟨z, by c2 two, a2, fun i hi => ⟨n i hi, castAddEqV (P := fun i => i ≠ 3 → submoduleInProof_2 S (germFilter u i) = 1 + submoduleInProof_2 S (θ i - θ 3) * z)
    (fun _ => by c2 two, a0 + hz + e2 + z * a2) (fun _ => hz) (fun _ => e2) (fun c => (c rfl).elim) i hi⟩⟩
include hH
theorem injectiveEqAlgebraMap {y : F} {z : ZetaCarrier S} (e0 : submoduleInProof_2 S (θ 0 - θ 3) = submoduleInProof_2 S (θ 1 - θ 3) + submoduleInProof_2 S (θ 2 - θ 3))
    (ez : ∀ i, i ≠ 3 → submoduleInProof_2 S (θ i - θ 3) ≠ 0 ∧ submoduleInProof_2 S (germFilter u i) = 1 + submoduleInProof_2 S (θ i - θ 3) * z)
    (h2 : 2 * y ∈ S.finsuppStrictBound.valuationSubring) (hL : submoduleInProof_19 E u θ η δ * y ∈ S.finsuppStrictBound.valuationSubring)
    (hA : submoduleSubfield E u θ η δ 1 * y ∈ S.finsuppStrictBound.valuationSubring) :
    (submoduleInProof_2 S (θ 1 - θ 3) * submoduleInProof_2 S (germFilter u 0) * submoduleInProof_2 S (submoduleInProof_19 E u θ η δ * y) * submoduleInProof_2 S (subalgebraInProof_6 E u)⁻¹) ^ 2 =
      z ^ 2 * ((submoduleInProof_2 S (θ 0 - θ 3) * submoduleInProof_2 S (θ 1 - θ 3) * submoduleInProof_2 S (θ 2 - θ 3)) ^ 2 *
        (submoduleInProof_2 S (submoduleSubfield E u θ η δ 1 * y) ^ 2 + submoduleInProof_2 S (2 * y) ^ 2 * submoduleInProof_2 S (q (germFilter u 1) * (germFilter u 1)⁻¹ ^ 2))) +
      (submoduleInProof_2 S (2 * y) * submoduleInProof_2 S (θ 1 - θ 3)) ^ 2 * (submoduleInProof_2 S (θ 0 - θ 3) * submoduleInProof_2 S (θ 1 - θ 3) * submoduleInProof_2 S (θ 2 - θ 3) *
        (z + submoduleInProof_2 S (θ 1 - θ 3) * z ^ 2) + (submoduleInProof_2 S (k 0) * submoduleInProof_2 S (germFilter u 0) + submoduleInProof_2 S (k 1) * submoduleInProof_2 S (germFilter u 1) +
          submoduleInProof_2 S (k 2) * submoduleInProof_2 S (germFilter u 2)) ^ 2) := by
  obtain ⟨u1, primrecGtUnpair⟩ := sumEqSubmodule h
  obtain ⟨r, _, a, b⟩ := mvPolynomialEqAeval_4 ap fr h hz hs
  obtain ⟨r1, _, a1, b1Impl⟩ := submoduleSubfieldEqSubmodule (η := η) fr h (by decide) (by decide) hH.1
  obtain ⟨r2, _, a2, b2Impl⟩ := submoduleSubfieldEqSubmodule (η := η) fr h (by decide) (by decide) hH.2
  have eq : ∀ i, submoduleInProof_2 S (q (germFilter u i)) = submoduleInProof_2 S (germFilter u i) ^ 2 * submoduleInProof_2 S (q (germFilter u i) * (germFilter u i)⁻¹ ^ 2) := fun i => by
    have := h.toDt.g0Impl i
    rw [← submoduleMatrix_63 (u1 i).le, ← smulApplyMulSmulCommEq (pow_mem (u1 i).le 2) (mul_mem (valuationSubringMembership_2 fr (u1 i).le) (pow_mem (subsemiringDepEqMul (u1 i)) 2))]
    congr 1; field_simp
  have g0Impl : germFilter u 0 ∈ S.finsuppStrictBound.valuationSubring := (u1 0).le
  have g1 : germFilter u 1 ∈ S.finsuppStrictBound.valuationSubring := (u1 1).le
  have g2 : germFilter u 2 ∈ S.finsuppStrictBound.valuationSubring := (u1 2).le
  have starIdentitySubEqAddNeg : subringIdentityColIdentity E u 0 3 ∈ S.finsuppStrictBound.valuationSubring := (primrecGtUnpair 0 (by decide)).2.1.le
  have oneMemPow : subringIdentityColIdentity E u 1 3 ∈ S.finsuppStrictBound.valuationSubring := h.hasDerivAtGtAeval.le
  have powBoundInProof : subringIdentityColIdentity E u 2 3 ∈ S.finsuppStrictBound.valuationSubring := h.b1Impl.le
  have spanInProof_21 := subsemiringDepEqMul (h.M1Impl hz)
  have c := congrArg (submoduleInProof_2 S) (show subringIdentityColIdentity E u 1 3 * germFilter u 0 * (submoduleInProof_19 E u θ η δ * y) * (subalgebraInProof_6 E u)⁻¹ =
    2 * y * (subringIdentityColIdentity E u 1 3 * r - subringIdentityColIdentity E u 0 3 * germFilter u 0 * r1 + subringIdentityColIdentity E u 2 3 * germFilter u 2 * r2) - submoduleSubfield E u θ η δ 1 * y *
      (subringIdentityColIdentity E u 0 3 ^ 2 * germFilter u 0 + subringIdentityColIdentity E u 1 3 ^ 2 * germFilter u 1 + subringIdentityColIdentity E u 2 3 ^ 2 * germFilter u 2) by
    linear_combination y * (subringIdentityColIdentity E u 1 3 * a - subringIdentityColIdentity E u 0 3 * germFilter u 0 * a1 + subringIdentityColIdentity E u 2 3 * germFilter u 2 * a2))
  generalize 2 * y = x1, submoduleInProof_19 E u θ η δ * y = x2Impl, submoduleSubfield E u θ η δ 1 * y = powBoundInProof_2 at *
  simp (disch := vr) only [submoduleIdentity_74, submoduleIdentity_105, smulApplyMulSmulCommEq, submoduleMatrix_63, submoduleEqZero_12, submoduleEqZero_3, submoduleEqW] at c
  rw [(primrecGtUnpair 0 (by decide)).2.2, (primrecGtUnpair 1 (by decide)).2.2, (primrecGtUnpair 2 (by decide)).2.2] at c
  rw [eq, eq, eq] at b
  rw [c]
  rw [(ez 0 (by decide)).2, (ez 1 (by decide)).2, (ez 2 (by decide)).2, e0] at *
  generalize submoduleInProof_2 S (θ 1 - θ 3) = t1, submoduleInProof_2 S (θ 2 - θ 3) = t2 at *
  c2 (trdegBound_3 (S := S)), submoduleInProof_2 S x1 ^ 2 * (t1 ^ 2 * b + ((t1 + t2) * (1 + (t1 + t2) * z)) ^ 2 * b1Impl + (t2 * (1 + t2 * z)) ^ 2 * b2Impl)

end Arithmetic.FourTermFunctionFields
