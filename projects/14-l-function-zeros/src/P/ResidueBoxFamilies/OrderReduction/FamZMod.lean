module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.RampProfiles.ActPiCongrLeft
public import P.GaloisReductionEstimates.EquivariantFamilies.FamIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ActProdCommTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

def zMod_111 (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def famZMod_9 {w : PairMemDomUpperData} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : FamImpl w (Box fun _ : τ => q)) : FamImpl w (∀ _k : τ × Fin N, ZMod q) :=
  FamilyOperations.comapSubmodule (zMod_111 N τ q) (FamilyOperations.uniqueApplySymmApply (zMod_111 N τ q)) (famBox_9 N y)

theorem comapSubmoduleGt_5 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : FamImpl w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun k : τ × Fin N => p k.1) (FamilyOperations.comapSubmodule (zMod_111 N τ q) (FamilyOperations.uniqueApplySymmApply _) y) lo U δ := by
  intro Q _ hQ hLogEqMulLeMulOfNonnegLeft J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => hLogEqMulLeMulOfNonnegLeft (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := PiCongrLeftActTheory.actComapSubmodule_2 (act := zMod_2) (act' := zMod_2) f (zMod_111 N τ q) (fun _ _ => rfl) hi
  refine PiCongrLeftActTheory.actInProof_12 (fun A hA => ?_) hl
  exact PiCongrLeftMapUnivEquivTheory.famIdentity (Equiv.prodComm τ (Fin N)) (fun k => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hA

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.ActProdCommTheory
