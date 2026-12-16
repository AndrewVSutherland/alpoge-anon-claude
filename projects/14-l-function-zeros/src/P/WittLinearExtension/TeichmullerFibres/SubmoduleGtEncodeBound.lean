module
public import P.WittLinearExtension.TeichmullerFibres.PowBoundFinsuppSingle
public import P.WittLinearExtension.TeichmullerFibres.ConeIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevPermApplyRevRevTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem submoduleGtEncodeBound (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) :
    L2Filtration.IsOpposite (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => encodeBound ι r α ω) 0)
      (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • finsuppSingle_17 r))).up) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have hNormLeT_2 : coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0 =
      FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact IsDenseLamTheory.coneIdentity_17 S ι hφ hU hUI ok hX (fun _ => r)
  show L2Filtration.IsOpposite (coneAevalIdentity S (m + 1) (submoduleInProof_86 r (m + 1) (gam U)) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 0)
    (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.powBoundInProof_16 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
  rw [hNormLeT_2, X.powBoundIdentity]
  exact FiniteMassSubmoduleSystem.coneInProof_5 _ _ (X.powBoundInProof_16 _).topInProof

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevPermApplyRevRevTheory
