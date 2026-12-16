module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
public import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

theorem gamEqSubmoduleSubfield (hU : IsOpen U) (hUI : U ⊆ windowRange p) {ξ : SubmoduleZModCarrier W (m + 1)}
    (hξ : LamGamCondition S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) :
    coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) 1 = ξ (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m)) (matrixInProof_53 r (1 : WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) c) := by
  have hZImpl : IsUniformLocal fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m) ω := by
    have h := matrixZModZModGt (p := p) (ι := ι) (1 : stableGLModPow p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
        fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m) ω := by
      funext ω l
      rw [IsDenseAtTopTheory.finrankLeTotalDegree]
    rwa [e] at h
  have hptImpl : ∀ (α : Fin (r + 1)) (ω : MixedSampleSpace),
      aevalIdentity_6 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m) ω) α =
        ∑ β, ((matrixInProof_53 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * isHomogeneousIdentity ι (basisVec (β : ℕ) : VectorModPow p m) ω := by
    intro α ω
    simp [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  have hE := PrimeCharPCondition_5.aevalIdentityGt hZImpl ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have hEImpl : IsUniformLocal fun ω (α : Fin (r + 1)) =>
      ∑ β, ((matrixInProof_53 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * isHomogeneousIdentity ι (basisVec (β : ℕ) : VectorModPow p m) ω := by
    convert hE using 1
    funext ω α
    exact (hptImpl α ω).symm
  have hframe : OrthonormalCondition (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) α l).coeff 0) =
        fun α => Pi.basisFun (PrimeFieldClosure p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold OrthonormalCondition
    rw [e]
    exact (Pi.basisFun (PrimeFieldClosure p) (Fin (r + 1))).linearIndependent
  have hmat : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) * (matrixInProof_53 r (1 : ℤ)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) =
      matrixInProof_53 r (1 : WittVectorSubfieldCarrier p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [matrixInProof_53, Matrix.map_apply]
  have hpullImpl := hξ.2.pull (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m)) (matrixInProof_53 r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) (evalEqZero_2 (m + 1) c) hZImpl hEImpl hframe
  unfold coneAevalIdentity
  rw [coneEqGam S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => aevalIdentity_6 ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m) ω) α) (evalEqZero_2 (m + 1) c) hE,
    ← hmat]
  refine (congrArg (fun E : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1)) => ξ E 1 (evalEqZero_2 (m + 1) c))
    (funext fun α => funext fun ω => hptImpl α ω)).trans ?_
  convert hpullImpl using 1

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
