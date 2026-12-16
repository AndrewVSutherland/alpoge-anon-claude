module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.GamEqSubmoduleSubfield

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.ZeroNeTopMeasurableConstTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem matrixEqOne_7 {R : Type*} [CommRing R] (s : R) : matrixInProof_53 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [matrixInProof_53]

theorem existsEncodeBoundSubgroupZMod (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c) :
    ∃ η : MonotoneCharZeroCondition p W.M, FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η := by
  have hL : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι 0 α ω) := by
    have h := matrixZModZModGt (p := p) (m := m) (ι := ι) (1 : stableGLModPow p m) (0 + 1)
    simpa [encodeBound, ResidueGeometry.column] using h
  have hZModIdentity_7 : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), aevalIdentity_6 v z = z := by
    intro v z
    simp [aevalIdentity_6, matrixEqOne_7]
  have hst : ∀ n : ℕ, ZeroFreeHalfPlane.MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hzeroImpl : ∀ a : FinSignTypeAttributeData 0, (∀ i, a i = 0) → ∀ v : ℤ,
      coneAevalIdentity S (m + 1) a (fun ω α => encodeBound ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [coneAevalIdentity, hZModIdentity_7]
    have h := ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (powBoundFinsuppSingle hφ (X := X) 0).totalDegreeIffEval = 0 :=
    (coneGam_2 (r := 0) S ι hφ hU hUI ok hX).1.trans (hzeroImpl _ (fun i => by
      fin_cases i; simp) 0)
  have hupImpl : (powBoundFinsuppSingle hφ (X := X) 0).up = 0 := by
    have h := submoduleGam (r := 0) S ι hφ hU hUI ok hX
    rw [hzeroImpl (submoduleInProof_86 0 (m + 1) (gam U)) (fun i => by simp [submoduleInProof_86]) 0,
      hzeroImpl (coneInProof_6 0 (m + 1) (gam U)) (fun i => by simp [coneInProof_6]) 0, RadialMetricAction.boxEqTop] at h
    exact h
  refine ⟨submonoidEnd.coeffEqSupport _ (gamEncodeBound (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (submonoidEnd.coeffEqSupport _ _).matrixInProof_16 ≠ ⊤
    rw [submonoidEnd.matrixEqZero_9]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := IsDenseLamTheory.gamEqSubmoduleSubfield (r := 0) S ι hU hUI hξ hc
    rw [matrixEqOne_7] at h
    rw [submonoidEnd.zIdentity_3, matrixEqOne_7]
    exact h
  · rw [hupImpl, submonoidEnd.valueEqZero_29, hdn, RadialMetricAction.matrixEqZero_2, neg_zero]
  · rw [hdn, submonoidEnd.valueEqZero_29, hupImpl, RadialMetricAction.matrixEqZero_2, neg_zero]
  · rw [hupImpl, hdn]
    simp [submonoidEnd.ringHomEqSupport, submonoidEnd.matrixEqZero_9]

end ArtinLSeries.ProjectiveLineCones.ZeroNeTopMeasurableConstTheory
