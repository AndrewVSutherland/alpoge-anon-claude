module

public import P.PrimeDigitModels.StableGLModPrimePower.LabDist

import P.PrimeDigitModels.StableGLModPrimePower.NaEqv
import P.PrimeDigitModels.StableGLModPrimePower.SubgroupZModOnePointZModPairAddData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
  [W.IsDense]

theorem LiftingModel.liftEqLab (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : window η l ⊆ S) {x : PrimePowerFiltrationRule W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (hiEndNNReal η l) (windowTent η l) q ∧ ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
      aevalEqRange W (aevalIdentity_4 η l)
              (fibZMod p (onePointZMod_5 p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨primeInProof_36, primeInProof_37, hb⟩ := LevelLift.existsIndicator h
  obtain ⟨g, hg⟩ := LevelLift.existsRangeAlgebraicIndependent (j := j) h
  have hu := LevelLift.aevalEqAlgebraMap h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := LevelLift.existsLimSig h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := LevelLift.submoduleZModFinrankIdentity g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := IsUniformLocal.residualByPowEqDecayLog h₀ hE
  have hG' := (LevelLift.leSuccSubmoduleZMod h hG).eqv.smul
  have hF : IsFixedByStabilizer (LevelLift.submoduleZMod_6 p j 0) (projFixedByStabilizer (LevelLift.submoduleZMod_6 p j 0) Φ) :=
    IsCompleteCAT0.projMembership ((submoduleMatrixIsClosed _).1.projIdentitySmul (submoduleMatrixIsClosed _).2) Φ
  have hl := hq.onePointInfty_4 h hG h₀ _ (LevelLift.isUnitMatrixZMod h) (6 : ZMod p)
    (show digitAt p 0 (LevelLift.comapIffValuation j (6 : ZMod p)) = 6 * digitAt p 0 1 by
      rw [LevelLift.zModEqOne_2, mul_one]; exact LevelLift.zModEqC 6)
  rw [← OnePointIcoTheory.labIdentity_5 hq.isCenteredEquivariant.eqv (hG' _) h₀, ← hl, hg.lEqZero, hg.singleIdentity_11,
    (eqvEqY (indepIff.1 (indepIff.1 LevelLift.submoduleZMod_19).1).1 hF).2]
  rw [show lab x _ (moveVar σ _) (moveVar σ _) = fun v => σ • lab x _ _ _ v from
    funext fun v => (OnePointIcoTheory.labIdentity_5 hx.isCenteredEquivariant.eqv (hG' _) h₀ σ v).symm, ← actSubmoduleGt,
    ← monoSubsetUnionRightEq _ (IsFixedByStabilizer.impMono hu.fix (indepIff.1 LevelLift.submoduleZMod_19).1.1),
    hΦ.cut (hΦ.aevalEqU h hG), RadialMetricAction.boxMidIdentityEq, ← hΦ.split h hG]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
