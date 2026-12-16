module

public import P.Framework.PointHyperplaneModels.CellDecompositions.PderivEqAeval
public import P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe2
public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
import P.Framework.PointHyperplaneModels.CellDecompositions.SigEventuallyLeNhds
import P.Framework.PointHyperplaneModels.CellDecompositions.ComputableSizedCondition
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory PerfectRingInfiniteTheory PerfectRingPosTheory
variable [IsAlgClosed K]
theorem matrixBound_54 (hM : M.mass = 1) {ι : Type} [Fintype ι] (𝒢 : ι → PointHyperplaneModel a)
    (h : ∀ i k, Compatible (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData (𝒢 i₀) ε) (Ψ : ZModTailDistSigData (𝒢 i₀).evalIdentity_3 ε), Φ.DerivationIntermediateFieldCondition ε ∧ (∀ i, Φ.AtTopCondition_3 (𝒢 i) ε) ∧
      conePairing Ψ.sig Ψ.fromBlocksIdentity - ε ≤ conePairing Φ.sig (a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compatible X (𝒢 i) := h i₀
  have hβ : L2Filtration.IsOpposite (X.h 1) (X.f 1) := (eqOrNeElim X 1).symm
  obtain ⟨η, hη, finrankBound_7⟩ := existsSubalgebraEndSubmoduleSystem hM hc h hε Finset.univ hε
  obtain ⟨j₁, hFibre, hIntegrableOnGtRel_2⟩ := icoEqTop hM X hη
  obtain ⟨j₂, hSubringMembershipIdentity_4, hIntegrableOnGtRel⟩ := icoEqTop hM X.evalIdentity_3 hε
  obtain ⟨B, hB, hBBound_6⟩ : ∃ B > 0, radius X.evalIdentity_3.onePointInfty_3 + ε + (p + 1) / 2 * radius (X.evalIdentity_3.f 0) ≤ B :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  obtain ⟨ϱ, hLamBound_3, j, hj, j', hj', θ', hIcoMembership, isOpenMemTarget⟩ := icoGe_2 hM (onePoint_7 p K) (onePoint_6 p X.pointFiltration) (topEqOrNe X)
    hβ (memMapZModMem fun s => by rw [leftInverseInvFunInjective]; exact (X.topConstSmul.setoidInProof_5 s).1)
    (div_pos hε hB) (max j₁ j₂) (max hFibre hSubringMembershipIdentity_4)
  obtain ⟨Φ₀, pointIsOfFinAddOrder, elimPos_10, -, hLeOfMaxLeLeftHj⟩ := hIntegrableOnGtRel_2 j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hLamBound_3) 0
    ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, hΨ, hLeOfMaxLeRight, -⟩ := hIntegrableOnGtRel j (le_of_max_le_right hj) ϱ (le_of_max_le_right hLamBound_3) θ' hIcoMembership
  obtain ⟨Φ, D, cut, small⟩ := finrankBound_7 Φ₀
  refine ⟨Φ, Ψ, subLeSubLeftMulLeMulOfNonnegRight_2 (cut.intermediateFieldAlgebraicNumbers 0 hLeOfMaxLeLeftHj) hε.le, fun i n hn => ?_, ?_⟩
  · interval_cases n
    · exact small i (Finset.mem_univ i)
    · linarith [addBound_209 (𝒢 i) Φ.H₀, small i (Finset.mem_univ i),
        cut.distLeMul_8 fun k => topStep (h i k), valueNonpos_12 elimPos_10 (hc i)]
    · linarith [cut.distLeMul_8 fun k => eqOrNeInl (h i k) 2, valueNonpos_4 elimPos_10 (hc i)]
  have hd : dist ((supportMonomial_3 p X.antipodal j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) Φ₀.sig ≤ ε / B := by
    rw [dist_comm, ZModTailDistSigData.sig, ZModTailDistSigData.H₀, pointIsOfFinAddOrder, topEqSetoid hM X, ZModTailDistSigData.sig, ZModTailDistSigData.H₀, hΨ, subgroupZModEqSetoid hM X hβ]
    exact isOpenMemTarget
  set c := supportMonomial_3 p X.antipodal j' 0 ϱ
  set u := a.smul (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity
  set w := a.smul (subgroupZMod_5 p 0 1) Ψ.sig
  have hn : radius u * (ε / B) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hB, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith [coneIdentityActIdentityEq_2 a (subgroupZMod_5 p 0 1) Ψ.fromBlocksIdentity, addBound_205 Ψ]) hε.le
  rw [← matrixIdentity_104 a (subgroupZMod_5 p 0 1), cut.sig hc (valueNonpos_12 elimPos_10 X.topConstSmul)]
  linarith [hxTopLe c (supportMonomial_5 X.antipodal j' 0 ϱ (subgroupZMod_45 hLeOfMaxLeRight (hc i₀))) w, matrixIdentity u Φ₀.sig,
    matrixLeDist u (c.valueNonnegPolynomialLe.mapFiltration w) Φ₀.sig, matrixIdentity u (c.valueNonnegPolynomialLe.mapFiltration w), mul_le_mul_of_nonneg_left hd
    (valueNonneg u), cut.matrixNonpos (fun i => subgroupZMod_45 hLeOfMaxLeRight (hc i)) Φ₀.sig]

theorem elimInrLeMatrix (hM : M.mass = 1) (d : ZModSubAppLeComapData a b) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b}
    (hX : d.NullCondition X X') (z : N.F) (hz : L2Filtration.PairingsCancelOnSteps X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ZModTailDistSigData X ε) (Ψ : ZModTailDistSigData X.evalIdentity_3 ε), (∀ Z, Φ.ElimInrCondition_2 ε Z) ∧ (∀ Y, Φ.elimInr ε Y) ∧ (∀ Z, Ψ.ElimInrCondition_2 ε Z) ∧
      (∀ Y, Ψ.elimInr ε Y) ∧ conePairing (d.linearMapIff (a.smul (subgroupZMod_5 p 0 1) Ψ.sig)) z - ε ≤ conePairing (d.linearMapIff Φ.sig) z := by
  obtain ⟨h₁, h₂⟩ := posEq hX
  have ho := X'.zeroNeOneSub
  rw [← h₁, ← h₂] at hz ho
  obtain ⟨realInProof_75, off⟩ := icoGe hM (topEqOrNe X) (eqOrNeElim X 1).symm _ (setoidInProof_12 X) (0 : K)
    d.toLaxHom ho z hz hε
  obtain ⟨j₁, hFibre, hIntegrableOnGtRel_2⟩ := icoEqTop hM X hε
  obtain ⟨j₂, hSubringMembershipIdentity_4, hIntegrableOnGtRel⟩ := icoEqTop hM X.evalIdentity_3 hε
  obtain ⟨θ, hθ, θ', hIcoMembership, hle⟩ := off (max realInProof_75 (max hFibre hSubringMembershipIdentity_4)) (le_max_left ..) (max j₁ j₂)
  obtain ⟨Φ, hΦ, pos, var, -⟩ := hIntegrableOnGtRel_2 _ (le_max_left ..) _ (le_max_of_le_right (le_max_left ..)) θ
    hθ
  obtain ⟨Ψ, hΨ, hLeOfMaxLeRight, hLeMaxRightLeMaxOfLeRight, -⟩ := hIntegrableOnGtRel _ (le_max_right ..) _ (le_max_of_le_right (le_max_right ..))
    θ' hIcoMembership
  refine ⟨Φ, Ψ, fun Z => subLeSubLeftMulLeMulOfNonnegRight (pos Z) hε.le, var, fun Z => subLeSubLeftMulLeMulOfNonnegRight (hLeOfMaxLeRight Z) hε.le, hLeMaxRightLeMaxOfLeRight, ?_⟩
  rw [ZModTailDistSigData.sig, ZModTailDistSigData.sig, ZModTailDistSigData.H₀, ZModTailDistSigData.H₀, hΦ, hΨ, topEqSetoid hM X, subgroupZModEqSetoid hM X (eqOrNeElim X 1).symm]
  exact hle

end ArithmeticProofFramework.ResidueGeometry
