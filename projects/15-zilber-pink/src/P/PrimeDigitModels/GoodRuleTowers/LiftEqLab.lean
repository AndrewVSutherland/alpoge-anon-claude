module
public import P.PrimeDigitModels.StableGLModPrimePower.LabDist
import P.PrimeDigitModels.StableGLModPrimePower.EqvCancel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l η' l' : ℝ} {G : PrimePowerFiltrationRule W j}

private theorem labEqZIdentity {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) (σ : mixedRenamingGroup) :
    lab q y (moveVar σ E₁) (moveVar σ E₂) = fun s => σ • lab q y E₁ E₂ s := by
  funext s
  rw [eq_comm, lab, isometrySmulLipschitzWithEq, hq σ _ (zModInfty hE s).1.computableGt, hy σ _ (zModInfty hE s).1.snd]
  cases s <;> rfl

theorem liftEqLab_2 [W.IsDense] (O : LiftingModel D η l G) (h : ResidueGeometry.IsAdmissibleWindow p η l)
    (hG : IsGoodRule D η l j G) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : window η' l' ⊆ S) {x : PrimePowerFiltrationRule W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (hiEndNNReal η' l') (windowTent η' l') q ∧ ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
      aevalEqRange W (aevalIdentity_4 η' l')
              (fibZMod p (onePointZMod_5 p) (lab x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        lab q (fun E => hiEndNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := LevelLift.existsRangeAlgebraicIndependent (j := j) h
  obtain ⟨primeInProof_36, primeInProof_37, hb⟩ := LevelLift.existsIndicator h'
  have hu := EqvConeTheory.aevalEqAlgebraMap h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := EqvConeTheory.existsLimSig h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := LevelLift.submoduleZModFinrankIdentity g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.residualByPowEqDecayLog hE
  rw [labEqZIdentity hx.isCenteredEquivariant.eqv (LiftingModel.liftGtAdd h hG O _).isCenteredEquivariant.eqv pl, ← actSubmoduleGt,
    labEqZIdentity hq.isCenteredEquivariant.eqv (LiftingModel.liftGtAdd h hG O _).isCenteredEquivariant.eqv pl,
    ← monoSubsetUnionRightEq σ (hu.fix.impMono LevelLift.submoduleZMod_19.computableGt.1), hΦ.cut (hΦ.aevalEqU h hG)]
  beta_reduce; congr 1
  rw [← hq.onePointInfty_4 h hG pl (LevelLift.matrixZMod_13 p j) (LevelLift.isUnitMatrixZMod h) ((6 : ZMod p) : OnePoint _)
    (by simp only [LevelLift.matrixZMod_13, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', LevelLift.zModEqOne_2, mul_one]
        exact LevelLift.zModEqC 6)]
  simp only [ConjMetricSpaceTheory.addIdentity_107, LevelLift.matrixZMod_13, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.submoduleZModIdentity_4, ← hg.submoduleZModIdentity_5]
  have fractionRingAlgebraMap : locInProof_3 (LevelLift.submoduleZMod_6 p j 0) (projFixedByStabilizer (LevelLift.submoduleZMod_6 p j 0) Φ) (LevelLift.submoduleZMod_6 p j 0) = projFixedByStabilizer _ Φ :=
    (eqvEqY (ConjMetricSpaceTheory.submoduleZModSubmoduleSubfield 0) (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 Φ).1).2
  rw [fractionRingAlgebraMap, boxMidIdentityEq]
  exact hΦ.split h hG

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
