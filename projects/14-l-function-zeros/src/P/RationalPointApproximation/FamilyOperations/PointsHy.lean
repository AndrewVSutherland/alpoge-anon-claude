module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.DistLeMul4
public import P.RationalPointApproximation.FamilyOperations.AddGt
public import P.RationalPointApproximation.FamilyOperations.SubMulPos
public import P.RationalPointApproximation.FamilyOperations.FamGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

section Points

variable {k : ℕ}

def dataInProof {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) : BinaryForms.Data w.A.M k :=
  supportMonomialData (fun v => matrixInProof_13 (ν v)) (fun v => onePointNeZero (ν v)) (pairwiseNeOnePoint hν) y R hy

theorem distLeMul_21 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (modInProof : IsUniformLocal (pairVariables A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hy' : ∀ v, BinaryForms.IsIntegerStepWithin (y' v) R')
    (hs : ∀ v, BinaryForms.IsIntegerStepWithin (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, IsFixedByStabilizer A (y v)) (hX : ∀ v, IsFixedByStabilizer X (y' v)) :
    dist ((dataInProof hν (fun v => y v ⊞₂ y' v) (R + R') hs).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((dataInProof hν y R hy).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (dataInProof hν y' R' hy').saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  SqrtOneDistLeMulTheory.distLeMul_49 hν hptImpl modInProof hy hy' hs hA hX

end Points

section pointsInProof_20

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem addGt_10 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : FamImpl w Γ) {o : ℝ} (hR : CoeffCondition_3 y (R / t) o) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  SqrtOneDistLeMulTheory.addGt_84 hν hptImpl hk ht y hR

theorem pointsInProof_2 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hCardLeR : R ≤ R') (z : Fin k → FamImpl w Γ) {o : ℝ}
    (hz : ∀ v, CoeffCondition_3 (z v) (R / t) o) : CondSuccCondition (aevalEqAlgebraMap hν pt t R z) (aevalEqAlgebraMap hν pt t R' z) (4 * o + 4 / t) :=
  SqrtOneDistLeMulTheory.subMulPos hν hptImpl hk ht hCardLeR z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem famGt {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hCardLeR : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, FamImpl w (Γ' α)) {o : ℝ} (hz : ∀ v α, CoeffCondition_3 (z v α) (R' / t) o) :
    CondSuccCondition (aevalEqAlgebraMap hν pt t R fun v => FamImpl.productSubmodules (z v)) (FamImpl.productSubmodules fun α => aevalEqAlgebraMap hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  SqrtOneDistLeMulTheory.famGt_11 hν hptImpl hk ht hCardLeR z hz

end pointsInProof_20

end FamilyOperations

end ArtinLSeries
