module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actGt_9 {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : FamImpl w Γ₁) {R : FamImpl w Γ₂} {y : FamImpl w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (FamImpl.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (comapSubmodule Prod.fst (toFunInvFunMap_2 (Φ := Γ₂)) L) (aevalIff : FamImpl w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [comapSubmodule, FamImpl.comapSubmodule, aevalIff]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (comapSubmodule Prod.snd (toFunInvFunMap (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X modInProof => ?_⟩
    have hu : IsUniformLocal fun o => ((A o).2, X o) :=
      comapGt (toFunInvFunMap (Φ := Γ₁)) _
        (comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ modInProof)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := actInProof_2 (eNNRealBound h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, FamImpl.famInProof_4, aevalIff])
  exact actInProof h2 (by simp)

end ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory
