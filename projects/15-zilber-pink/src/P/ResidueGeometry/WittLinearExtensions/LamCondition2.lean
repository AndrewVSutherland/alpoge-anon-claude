import P.ResidueGeometry.WittLinearExtensions.GamLamCondition
import P.ResidueGeometry.WittLinearExtensions.PrimeNeZeroCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamSubmoduleCondition_9 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)), LamGamCondition S U lam m ξ →
    LamGamCondition S U lam o finiteIndexInProof → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
      (∀ k, ∃ r : ℤ, (p : WittVectorSubfieldCarrier p) ^ (o + 1) ∣ w () k - r) →
      finiteIndexInProof (fun α ω => ResidueGeometry.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def LamSubmoduleCondition_15 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MixedSampleSpace → ZMod (p ^ (m + 1))), LamGamCondition S U lam m ξ → LamGamCondition S U lam o finiteIndexInProof →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    (∃ N : MatrixZModCondition W.M, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) ξ (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0) true N ∧
      N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) ∧ N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1)) ∧
    ∃ N' : MatrixZModCondition W.M, MatrixSubfieldCondition (S.gramEqDet (gam U) (o + 1)) finiteIndexInProof
        (fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) ∧ N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0)

def ArithmeticAllDegreesFormCondition_96 : Prop := PrimeNeZeroCondition_7 → PrimeNeZeroCondition_4 → LamSubmoduleCondition_15

def LamSubfieldCondition_4 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PrimeFieldClosure p)ˣ) (Za : MixedSampleSpace → ZMod (p ^ (m + 1))) (N N' : MatrixZModCondition W.M), c ≤ o →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) → N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      CondSuccCondition (subgroupSub (N'.tor p D (adjoinRoot D t⁻¹)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))
        (subgroupSub (N.tor p D (adjoinRoot D t)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))
        (C / (p : ℝ) ^ D)

def LamSubmoduleCondition_16 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmoduleZModCarrier W (m + 1)) (finiteIndexInProof : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MixedSampleSpace → ZMod (p ^ (m + 1))) (c : ℕ) (t : PrimeFieldClosure p), LamGamCondition S U lam m ξ → LamGamCondition S U lam o finiteIndexInProof →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    finiteIndexInProof (fun b ω => ResidueGeometry.lowDigits p (o + 1) (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω))
             (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0) (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def ArithmeticAllDegreesFormCondition_56 : Prop := PrimeSubfieldCondition_2 → LamSubmoduleCondition_9 → LamSubmoduleCondition_15 → LamSubfieldCondition_4 → LamSubmoduleCondition_16

def LamCondition_30 : Prop := LamSubmoduleCondition_16 → PrimeNeZeroCondition_3 fun S U lam m => LamSubmoduleCondition_2 S U lam m DerivationMatrixPosValuationData

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
