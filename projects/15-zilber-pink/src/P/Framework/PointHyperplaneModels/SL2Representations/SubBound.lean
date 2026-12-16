module

public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
import P.Framework.PointHyperplaneModels.SL2Representations.DistBound
import P.Framework.PointHyperplaneModels.SL2Representations.AntiChooseZeroSucc

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem OnePointTopPlaceData.stepBoundInProof_2 {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ)
    (G : SubalgebraEndIdemSupportIdentityData_2 M)
    (hG : ∀ i : ℤ, G.oneLeFinrank i = (L (0 : K)).step (i / p ^ j) ∧
      G.valuationStrictBound_2 i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤
      (L (1 : K)).step (β - n / p ^ j) := by
  have h0 := SubAddChooseEqTheory.zModEqOnePoint (K := K) p
  have a0 : ∀ a, (L (0 : K)).rankMeasure {a} = 0 := fun a => by rw [← h0]; exact ha _ a
  have o := hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  rw [h0, SubAddChooseEqTheory.onePointIdentity_4] at o
  let S : SubAddChooseEqTheory.SubringGenEvalCanData M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => o.isComplLinearMap (a0 a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.stepBoundInProof_2 p rfl a0 (v := (1, 1)) (by simp) (SubAddChooseEqTheory.distBound_21 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem subBound_24 (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) ≤ P (j - n) :=
  ⟨SubAddChooseEqTheory.oneIdentityAckMembership G anti h, SubAddChooseEqTheory.strongInductionOnOneIdentity G h⟩
end ArithmeticProofFramework.ResidueGeometry
