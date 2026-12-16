module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

def torInProof_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (N : ℕ → MatrixZModCondition M) (p D : ℕ) (t : Kˣ) : ℕ → (mvPolynomialMatrix M)ˣ
  | 0 => 1
  | j + 1 => (N j).tor p D t ^ j * torInProof_4 N p D t j

def matrixInProof_473 {p : ℕ} [Fact p.Prime] (r : ℕ) (t : WittVectorSubfieldCarrier p) (j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun i l => if (l : ℕ) < j then t ^ (l : ℕ) * matrixInProof_53 r (1 : WittVectorSubfieldCarrier p) i l else matrixInProof_53 r (1 : WittVectorSubfieldCarrier p) i l

theorem unitsEqTor_2 {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (N : ℕ → MatrixZModCondition M) (p D : ℕ) (t : Kˣ) (j : ℕ) :
    Units.map (appIdentitySub Φ).toMonoidHom (torInProof_4 N p D t j) = torInProof_4 (fun l => (N l).map h) p D t j := by
  induction j with
  | zero => simp [torInProof_4]
  | succ j ih =>
    simp only [torInProof_4, map_mul, map_pow, ih]
    rw [MatrixZModCondition.unitsEqTor (N j) h p D t]

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
