import P.ResidueGeometry.WittLinearExtensions.LamCondition2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamSubmoduleCondition_14 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MixedSampleSpace → ZMod (p ^ (m + 1))), LamGamCondition S U lam m ξ → LamGamCondition S U lam o finiteIndexInProof →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    (∃ I : Finset MixedAlphabetIndex, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MixedAlphabetIndex)) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    (∃ N : MatrixZModCondition W.M, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) ξ (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0) true N ∧
      N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) ∧ N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1)) ∧
    ∃ N' : MatrixZModCondition W.M, MatrixSubfieldCondition (S.gramEqDet (gam U) (o + 1)) finiteIndexInProof
        (fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) ∧ N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0)

def ArithmeticAllDegreesFormCondition_53 : Prop := PrimeNeZeroCondition_7 → PrimeNeZeroCondition_4 → LamSubmoduleCondition_14

def LamSubmoduleCondition_13 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MixedSampleSpace → ZMod (p ^ (m + 1))) (c : ℕ) (t : PrimeFieldClosure p), LamGamCondition S U lam m ξ → LamGamCondition S U lam o finiteIndexInProof →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    (∃ I : Finset MixedAlphabetIndex, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MixedAlphabetIndex)) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    finiteIndexInProof (fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω))
             (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0) (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def ArithmeticAllDegreesFormCondition_58 : Prop := PrimeSubfieldCondition_2 → LamSubmoduleCondition_9 → LamSubmoduleCondition_14 → LamSubfieldCondition_4 → LamSubmoduleCondition_13

def LamCondition_12 : Prop := LamSubmoduleCondition_13 → PrimeNeZeroCondition_3 fun S U lam m => LamSubmoduleCondition_2 S U lam m DerivationMatrixPosValuationData

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
