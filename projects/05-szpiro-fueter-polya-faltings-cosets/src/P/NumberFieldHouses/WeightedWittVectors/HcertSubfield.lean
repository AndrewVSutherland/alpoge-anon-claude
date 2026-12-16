import P.NumberFieldHouses.WeightedWittVectors.ArithmeticConditionCondition
import P.NumberFieldHouses.WeightedWittVectors.PrimeMvPolynomialCondition2
import P.AbcPolynomialMethod.AbcNullCertificates.SubfieldGrpOver

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

theorem hcertSubfield (inverseInProof_4 : PrimeCharPCondition_15) (totalDegreeXPow : PrimeSubmoduleCondition_2) (powLePowRight_3 : MvPolynomialIsHomogeneousCondition_16) (stepsInProof : CardPrimeCondition_6)
    (lKCondition : PrimeMvPolynomialCondition_38) (hRootInProof_9 : MvPolynomialMvPolynomialCondition) (hIso : PrimeWittVectorCondition_2) (mulPos_21 : PrimeCharPCondition_22) (mulPos_20 : PrimeCharPCondition_37)
    (hInv : PrimeCharPCondition_14) (hRootInProof_10 : PrimeDepCondition) (hRoot : PrimeWittVectorCondition_3) (finrankLog_3 : PrimeWittVectorCondition_6) (hRootInProof_18 : PrimeDepCondition_3)
    (primeCondition_31 : PrimeCondition_4) (clsInProof_10 : PrimeInjectiveCondition) (overInProof_24 : InjectiveMvPolynomialCondition_2) (hOne : PrimeConditionCondition_6)
    (mulPos_22 : ArithmeticConditionCondition_3) : CardPrimeCondition := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ submoduleMaxBeta_3 d q s l m κ (d + 1) := by
    unfold submoduleMaxBeta_3 submoduleMaxBeta_5
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1) := by omega
  have hSB : cardInProof d q r s l m κ =
      100 * d * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1)) := rfl
  have hr2Impl : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ submoduleMaxBeta_3 d q s l m κ (d + 1) := by
      unfold submoduleMaxBeta_3 submoduleMaxBeta_5
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ (ResidueGeometry.PrimeFieldClosure p) h ∈
        submoduleInProof_143 p (ResidueGeometry.PrimeFieldClosure p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (ResidueGeometry.PrimeFieldClosure p) (L.root i) (r ^ 2) (L.hInjectiveGtRoot i) hr2Impl hκ
  choose h δ hh using cert
  refine ⟨univErase_6 d (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) δ, ?_⟩
  rw [← hRootInProof_9 (ResidueGeometry.PrimeFieldClosure p) d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ]
  have hkkImpl : 2 * (cardInProof d q r s l m κ / 2) ≤ k := by omega
  refine Arithmetic.A.arithmeticMembership (F := fun j => grpOver p (arithmeticInProof_34 d r m) (ResidueGeometry.PrimeFieldClosure p)
    (mvPolynomialInProof_43 (ResidueGeometry.PrimeFieldClosure p) d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ j)) hd hkkImpl ?_ ?_ ?_
  · exact mulPos_22 hInv hRootInProof_10 hRoot finrankLog_3 hRootInProof_18 primeCondition_31 clsInProof_10 overInProof_24
      (hOne hInv hRootInProof_10 hRoot finrankLog_3 hRootInProof_18 primeCondition_31 clsInProof_10 overInProof_24) hIso mulPos_21 mulPos_20 inverseInProof_4 totalDegreeXPow q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact stepsInProof inverseInProof_4 totalDegreeXPow powLePowRight_3 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := lKCondition q s l m κ d r hd (by omega) hr p (ResidueGeometry.PrimeFieldClosure p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨depIffSupport.2 fun a ha => le_trans (depIffSupport.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end Arithmetic.BinaryForms.WittVectorWeights
