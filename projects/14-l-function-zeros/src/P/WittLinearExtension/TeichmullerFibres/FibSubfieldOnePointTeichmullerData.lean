module
public import P.WittLinearExtension.TeichmullerFibres.PowBoundFinsuppSingle
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZModFixOnePointData
public import P.WittLinearExtension.TeichmullerFibres.OnePointEqSubmonoidEnd
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.GamEqZero
public import P.WittLinearExtension.TeichmullerFibres.HcellTsubMul
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def subfieldInProof_39 (v : PrimeFieldClosure p) : GL (Fin 2) (PrimeFieldClosure p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def gamEncodeBound (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound ι r α ω) 1

structure FibSubfieldOnePointTeichmullerData (ξ : SubmoduleZModCarrier W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : MonotoneCharZeroCondition p W.M) : Prop where
  transNeENNReal : η.MatrixSubmonoidEndCondition
  fib : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 →
    η.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (evalEqZero_2 (m + 1) c)
  encardIdentity : submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (powBoundFinsuppSingle hφ (X := X) r).up η =
    -conePairing (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval (gamEncodeBound (U := U) (m := m) S ι c)
  hSubmonoidEndEqMatrix : submonoidEnd.isIntegralToSubring OnePoint.infty (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval η = -conePairing (powBoundFinsuppSingle hφ (X := X) r).up (gamEncodeBound (U := U) (m := m) S ι c)
  dg : η.ringHomEqSupport ≤ -conePairing (powBoundFinsuppSingle hφ (X := X) r).up (gamEncodeBound (U := U) (m := m) S ι c) - conePairing (powBoundFinsuppSingle hφ (X := X) r).totalDegreeIffEval (gamEncodeBound (U := U) (m := m) S ι c)

theorem existsMeasurePrimeGam (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c) :
    ∃ η : MonotoneCharZeroCondition p W.M, FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < weightInner p (gam U) (gam U) := ok.pos
  have h1 : (finsuppSingle_19 r) 1 = 1 := by
    unfold finsuppSingle_19
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -finsuppSingle_19 r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (powBoundFinsuppSingle hφ (X := X) r).up.rankMeasure {a} = 0 := fun a => by
    show (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-finsuppSingle_19 r)).up).rankMeasure {a} = 0
    rw [FiniteMassSubmoduleSystem.coneIdentity_3]
    exact ArtinLSeries.ProjectiveLineCones.powBoundEqZero X hκ hk a
  obtain ⟨hNu, hNdImpl⟩ := TsubMulFinsetSumApplyTheory.coneGam_5 S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, hSLeUniv, h0, hinf, torsionPoints⟩ := ArtinLSeries.ProjectiveLineCones.onePointEqSubmonoidEnd (N := powBoundFinsuppSingle hφ (X := X) r) hat hNu hNdImpl
    (TsubMulFinsetSumApplyTheory.gamEqZero_7 S ι hU hUI hc) (TsubMulFinsetSumApplyTheory.gamEncodeBound_3 S ι hφ hU hUI ok hX hc)
    (fun s => ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p s)) (evalEqZero_2 (m + 1) c))
    (fun s => subgroupSubGt_2 S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => hSLeUniv s (Units.ne_zero s) hs, h0, hinf, torsionPoints⟩

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
