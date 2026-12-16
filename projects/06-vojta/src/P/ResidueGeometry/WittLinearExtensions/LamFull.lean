import P.ResidueGeometry.WittLinearExtensions.LamGamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

theorem lamGt_19 (faceInProof : PrimeNeZeroCondition_66) (zMod_57 : PrimeNeZeroCondition_64)
    (product : PrimeNeZeroCondition_60) (levels : LamSubfieldCondition_2) (base : LamSubfieldCondition_3) :
    PrimeNeZeroCondition_3 fun S U lam _ => GamLamCondition S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨valuationIdentity_2, subMembership⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := faceInProof p W (o + 1) _ ξ _ (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) (fun y => (X.finsuppEqAdd y).map hφ)
    hξ.2 hξ.1.1 valuationIdentity_2 subMembership
  have subfieldInProof_2 := zMod_57 p W (o + 1) _ ξ _ _ odd hξ.1.1 valuationIdentity_2 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 valuationIdentity_2 subfieldInProof_2 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem lamFull_3 (faceInProof : PrimeNeZeroCondition_66) (zMod_57 : PrimeNeZeroCondition_64)
    (product : PrimeNeZeroCondition_60) (levels : LamSubfieldCondition_2) (base : LamSubfieldCondition_3) (ackGt_2 : LamGamCondition_5) :
    LamGamCondition_2 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact ackGt_2 p W Dg S U lam m hU hI ok full agree
    (lamGt_19 faceInProof zMod_57 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
