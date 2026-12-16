import P.ResidueGeometry.WittLinearExtensions.LamCondition2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamGamCondition_3 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : MatrixZModCondition W.M),
    N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) → N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    L2Filtration.TopComapBoundConstData (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.totalDegreeIffEval else N'.totalDegreeIffEval)

def LamSubmoduleCondition_12 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MixedSampleSpace → ZMod (p ^ (m + 1))) (N N' : MatrixZModCondition W.M), c ≤ o →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 1 : VectorModPow p m)) → N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) 1) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    L2Filtration.PairingsCancelOnSteps (N'.up ⊞₂ N.up) (N'.totalDegreeIffEval ⊞₂ N.totalDegreeIffEval)
      (S.G (gam U) (o + 1) (o + 1) (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))

def LamSubmoduleCondition_11 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MixedSampleSpace → ZMod (p ^ (m + 1))) (N' : MatrixZModCondition W.M), c ≤ o →
    (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω)) = isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o) →
    IsUniformLocal (fun ω b => submoduleZMod_20 Za (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m)) 0 b ω) →
    N'.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (basisVec 0 : VectorModPow p o)) → N'.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.TorCondition p D c'
      (S.G (gam U) (o + 1) (o + 1) (fun ω => ResidueGeometry.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomogeneousIdentity ι (basisVec 1 : VectorModPow p m) ω)))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
