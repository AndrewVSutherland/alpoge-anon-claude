import P.NumberFieldHouses.EffectiveCurveHeights.IteEqRightMonic
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial SystemLeadCondition

namespace NumberFieldNatDegreeCondition

theorem mvPolynomialIdentity_509 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : DepTauCardDepData a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    idealEqLog G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.mvPolynomialInProof_112 (SystemLeadCondition.evalDistinct_2 a N G) (SystemLeadCondition.evalDistinct_2 a N H)) := by
  have h := D.normIdentity_4 (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (evalDistinct_9 hG).monic
    (SystemLeadCondition.evalDistinct_2 a N H)
  have hDLeG : (SystemLeadCondition.evalDistinct_2 a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    evalDistinctEqH hG.deg.le hG.wt
  have logInProof_5 : (SystemLeadCondition.evalDistinct_2 a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := evalDistinctEqH hH hc
  rw [hDLeG, logInProof_5] at h
  exact h.symm

theorem mvPolynomialEvalDistinct_2 {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : DepTauCardDepData a N G)
    (H : (𝓞 F)[X][X]) : (D.mvPolynomialInProof_112 (SystemLeadCondition.evalDistinct_2 a N G) (SystemLeadCondition.evalDistinct_2 a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hmapImpl := D.normIdentity_4 (MvPolynomial.map (algebraMap (𝓞 F) F)) (evalDistinct_9 hG).monic (SystemLeadCondition.evalDistinct_2 a N H)
  rw [evalDistinctIdentity_10, evalDistinctIdentity_10] at hmapImpl
  have errInProof_15 := evalDistinct_9 (hG.map (algebraMap (𝓞 F) F))
  have hres := D.finrankBoundIsHomogeneous (w := a * N) (⟨errInProof_15.monic, errInProof_15.deg, errInProof_15.hom⟩ : D.SubfieldWittVectorCondition a N _)
    (H := SystemLeadCondition.evalDistinct_2 a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact evalDistinctCoeff a N _ i)
    (fun i hi => by
      rw [evalDistinctEqCoeff]
      split_ifs with hiN
      · exact absurd (Nat.mul_le_mul_left a hiN) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.mvPolynomialInProof_112 (SystemLeadCondition.evalDistinct_2 a N G) (SystemLeadCondition.evalDistinct_2 a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.mvPolynomialInProof_112, hmapImpl] at h2
  exact h2

def hcoeffInProof_2 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem powBoundInProof_1628 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (hcoeffInProof_2 a N d : ℝ) ≤ algebraMapIdentity a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have complexInProof_7 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : hcoeffInProof_2 a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc hcoeffInProof_2 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold algebraMapIdentity
  exact_mod_cast h

end NumberFieldNatDegreeCondition

open NumberFieldNatDegreeCondition in
theorem hbasisApplyValueNonneg (hres : D.NumberFieldFinrankCondition_35 hcoeffInProof_2) : NumberFieldNatDegreeCondition := by
  intro a N F _ _ matrixSubmoduleZMod H Λ ha hN hLe_48 hH hc hbasisApply hCoeffBound
  have hΛ : 0 ≤ Λ := hbasisApply.valueNonneg_3
  have hP := mvPolynomialEvalDistinct_2 hLe_48 H
  have hcoeff : ∀ j, (idealEqLog matrixSubmoduleZMod H).coeff j = (D.mvPolynomialInProof_112 (SystemLeadCondition.evalDistinct_2 a N matrixSubmoduleZMod) (SystemLeadCondition.evalDistinct_2 a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [mvPolynomialIdentity_509 hLe_48 hH hc]
    exact mvPolynomialEqCoeff_19 hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra hNeInProof
    have hw := hP hNeInProof
    rw [Arithmetic.D.finsuppEqAdd_6] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (SystemLeadCondition.evalDistinct_2 a N matrixSubmoduleZMod) (SystemLeadCondition.evalDistinct_2 a N H) Λ hΛ
      (evalDistinct_9 hLe_48) (evalDistinctLeN a N H)
      (fun i => (evalDistinctCoeff a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (hbasisApply.evalDistinct_2 a N) (hCoeffBound.evalDistinct_2 a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (hcoeffInProof_2 a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (powBoundInProof_1628 ha hN) (by linarith))

end Arithmetic.IntegralPoints
