module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.ConeRevGtEncodeBound2
public import P.WittLinearExtension.TeichmullerFibres.MatrixSubmonoidEnd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gamAntitoneCondition_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) (hfc : UnivFilterCondition_2 p (gam_2 c U)) :
    ∀ y, AntitoneCondition (m + 1) y → UnivFilterCondition_2 p (gam_2 y U) → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) ≤
        submonoidEnd.isIntegralToSubring OnePoint.infty (coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω)) η := by
  intro y hy hfy hgy
  obtain ⟨w, hsplit, complexInProof_8, hvalImpl⟩ :=
    RevMeasurableSetTheory.coneRevGtEncodeBound_3 S ι hφ hU hUI ok hX hc hfc hy hfy hgy
  have hcst := RevMeasurableSetTheory.matrixSubmonoidEnd S ι hφ hU hUI ok hξ hX hc hη complexInProof_8
  have prodMulDistribHprod := submonoidEnd.addBound_8 η OnePoint.infty (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval w
  rw [hη.hSubmonoidEndEqMatrix, ← hsplit, hcst] at prodMulDistribHprod
  linarith

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2
