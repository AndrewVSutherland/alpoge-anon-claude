module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {J : Type*} {x x' : J → X}

private def finrankIdentityLowRange (x x' : J → X) (z : X) : Prop := ∀ j, IdealIndRenameBindData (x j) (x' j) z

private def coneImpl (x x' : J → X) : Set X :=
  {y | ∃ y', y ⊞₂ y' = 0 ∧ finrankIdentityLowRange x x' y ∧ finrankIdentityLowRange x x' y' ∧ ∀ z, finrankIdentityLowRange x x' z → IdealIndRenameBindData y y' z}

private theorem coneInProof_40 (topInProof : ∀ j, x j ⊞₂ x' j = 0) : SmulBoxMatrixInfixlData (coneImpl x x') where
  zero := ⟨0, boxEqTop 0, fun _ => evalIff_2 _ _, fun _ => evalIff_2 _ _, fun z _ => by simp [IdealIndRenameBindData]⟩
  smul c _ := fun ⟨a', o, isNonarchimedeanFactorial, ka', hp⟩ => ⟨c • a', valueEqZero_12 o c, fun j => (isNonarchimedeanFactorial j).smul c,
    fun j => (ka' j).smul c, fun z hz => (hp z hz).stepCondition c⟩
  box a := by
    rintro ⟨a', o, isNonarchimedeanFactorial, ka', hp⟩ b ⟨b', o', cardFactorial, kb', hq⟩
    obtain ⟨e, hparImpl⟩ := matrixIdentityHnEq o' o (hq a isNonarchimedeanFactorial) (hq a' ka')
    exact ⟨a' ⊞₂ b', e, fun j => IdealIndRenameBindData.box (topInProof j) (isNonarchimedeanFactorial j) (cardFactorial j),
      fun j => IdealIndRenameBindData.box (topInProof j) (ka' j) (kb' j), fun z hz => hparImpl z (hq z hz) (hp z hz)⟩
  add a ha b := by
    rintro ⟨b', o, -, -, hq⟩ z hz
    exact IdealIndRenameBindData.matrixBound o (hq a ha.choose_spec.2.1) (hq z hz.choose_spec.2.1)

end Cone

theorem RadialMetricAction.existsEvalIffHy {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
    {J : Type*} {x x' : J → X} (topInProof : ∀ j, x j ⊞₂ x' j = 0)
    (par : ∀ i j, IdealIndRenameBindData (x i) (x' i) (x j) ∧ IdealIndRenameBindData (x i) (x' i) (x' j)) :
    ∃ 𝒦 : Set X, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, IdealIndRenameBindData (x j) (x' j) y :=
  ⟨coneImpl x x', coneInProof_40 topInProof,
    fun j => ⟨⟨x' j, topInProof j, fun i => (par i j).1, fun i => (par i j).2, fun _ hz => hz j⟩,
      ⟨x j, (boxMidIdentityEq _ _).trans (topInProof j), fun i => (par i j).2, fun i => (par i j).1,
        fun _ hz => (hz j).symm⟩⟩,
    fun j _ hy => hy.choose_spec.2.1 j⟩

theorem L2Filtration.TopComapBoundConstData.existsTopComapBound {L : Type*} [CompleteRankLattice L] {J : Type} {x x' : J → L2Filtration L}
    (h : L2Filtration.TopComapBoundConstData x x') :
    ∃ 𝒦 : Set (L2Filtration L), SmulBoxMatrixInfixlData 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧
      ∀ j, ∀ y ∈ 𝒦, L2Filtration.PairingsCancelOnSteps (x j) (x' j) y := by
  obtain ⟨𝒦, f, m, p⟩ := RadialMetricAction.existsEvalIffHy h.topInProof fun i j =>
    ⟨(h.topInProof i).iffStepAddComm.1 (h.comapBound i j).1, (h.topInProof i).iffStepAddComm.1 (h.comapBound i j).2⟩
  exact ⟨𝒦, f, m, fun j y hy => (h.topInProof j).iffStepAddComm.2 (p j y hy)⟩

end ArithmeticProofFramework
