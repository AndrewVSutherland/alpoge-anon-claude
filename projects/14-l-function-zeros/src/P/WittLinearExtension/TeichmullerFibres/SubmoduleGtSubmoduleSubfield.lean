module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix
public import P.WittLinearExtension.TeichmullerFibres.ConeIdentity
public import P.WittLinearExtension.TeichmullerFibres.PowBoundEqGam

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem submoduleGtSubmoduleSubfield (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) :
    L2Filtration.PairingsCancelOnSteps (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0)
        (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        (coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 1) ∧
      L2Filtration.PairingsCancelOnSteps (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0)
        (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        ((X.powBoundInProof_16 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).map hφ).up := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have hNormLeT_2 : coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0 =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact coneIdentity_17 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).totalDegreeIffEval := by
    rw [X.powBoundIdentity]
    rfl
  rw [hNormLeT_2, hneg]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hyΦ⟩ := TsubMulSingleMemSupportedTheory_2.powBoundEqGam S ι hφ hU hUI ok hX hc
    rw [← hyΦ]
    exact (ResidueGeometry.coneInProof_4 φ (hφ Unit)).2 hy
  · exact (ResidueGeometry.coneInProof_4 φ (hφ Unit)).2 (X.powBoundInProof_86 _ _).1

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
