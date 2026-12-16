module

public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import P.Framework.PointHyperplaneModels.SL2Representations.StepHz
import P.Framework.PointHyperplaneModels.SL2Representations.SubDegLowFlagData

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

omit [Infinite K] in
theorem existsStab (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.valuationStrictBound_2 i))
    (c₂ : ∀ i, IsCompl (P i) (G.oneLeFinrank (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) ≤ P (j - n)) :
    ∃ S : SubalgebraEndUZeroStabData M, S.toSubalgebraEndIdemSupportIdentityData_2 = G ∧ (∀ i, (G.oneLeFinrank i).subInProof_3 (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, LowOrbitRangeActionData (P i) (G.valuationStrictBound_2 i) T) →
        (∀ i, LowOrbitRangeActionData (P i) (G.oneLeFinrank (-i)) T) → S.DerivationIntermediateFieldCondition T := by
  have hl : ∀ i, G.evalEqZero_8.valuationStrictBound_2 i = G.oneLeFinrank (-i) := IdemStabTheory.leAntisymmISupEq_2 G
  obtain ⟨U, u, hu⟩ := IdemStabTheory.appBound G anti c₁ k₁
  obtain ⟨V, v, hvImpl⟩ := IdemStabTheory.appBound G.evalEqZero_8 anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [IdemStabTheory.subIdentity_64]; convert k₂ n j using 4; simp only [stabInProof_2]; ring_nf
  refine ⟨⟨G, U, V, u, v, hu.zero, hvImpl.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, hvImpl.add, fun i => by rw [hu.flag, ← G.leAntisymmISupEq, hvImpl.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.adjoinLeSubmodule T hπ h₁ l, hvImpl.adjoinLeSubmodule T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  · have := hvImpl.deg (-i - l - 1) l; dsimp only [SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8] at this; ring_nf at this ⊢; exact this
  · have := hvImpl.low β (-i - l - 1) l; dsimp only [SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8] at this; ring_nf at this ⊢; exact this
  · have := hvImpl.up β (-i - 1) (-j - 1) (by omega); dsimp only [SubalgebraEndIdemSupportIdentityData_2.evalEqZero_8] at this; ring_nf at this
    exact this

end ArithmeticProofFramework.ResidueGeometry
