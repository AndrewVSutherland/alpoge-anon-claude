module
public import P.WittLinearExtension.TeichmullerFibres.SubgroupSubGt2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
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

theorem addGtSubmoduleSubfield (m r : ℕ) : IsUniformLocal (fun ω (α : Fin (r + 1)) => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω) := by
  have h := matrixZModZModGt (p := p) (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω (α : Fin (r + 1)) => isHomogeneousIdentity ι (basisVec (α : ℕ) : VectorModPow p m) ω := by
    funext ω l
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

theorem isUnitWittVector {n : ℕ} {w : Matrix (Fin n) (Fin n) (WittVectorSubfieldCarrier p)} (h : IsUnit w.det) :
    OrthonormalCondition w := by
  have e : (w.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PrimeFieldClosure p)).det = WittVector.constantCoeff w.det :=
    (RingHom.map_det _ _).symm
  have hu : IsUnit (w.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PrimeFieldClosure p)) := by
    rw [Matrix.isUnit_iff_isUnit_det, e]
    exact h.map _
  exact Matrix.linearIndependent_rows_iff_isUnit.2 hu

theorem matrixIdentity_1235 (t : WittVectorSubfieldCarrier p) (j : ℕ) :
    matrixInProof_473 r t j = matrixInProof_53 r (1 : WittVectorSubfieldCarrier p) *
      Matrix.diagonal (fun l : Fin (r + 1) => if (l : ℕ) < j then t ^ (l : ℕ) else 1) := by
  ext i l
  simp only [matrixInProof_473, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs <;> ring

theorem matrixIdentityMatrix {t : WittVectorSubfieldCarrier p} (ht : IsUnit t) (j : ℕ) : OrthonormalCondition (matrixInProof_473 r t j) := by
  refine isUnitWittVector ?_
  rw [matrixIdentity_1235, Matrix.det_mul, matrixEqOne_9, one_mul, Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun l _ => ?_
  split_ifs
  · exact ht.pow _
  · exact isUnit_one

theorem submoduleSubfieldIdentity_9 {ξ : SubmoduleZModCarrier W (m + 1)} (hξ : LamGamCondition S U lam m ξ) {t : WittVectorSubfieldCarrier p} (ht : IsUnit t)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) :
    ξ (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m)) (matrixInProof_473 r t (r + 1)) a = ξ (fun l : Fin (r + 1) => isHomogeneousIdentity ι (basisVec (l : ℕ) : VectorModPow p m)) (matrixInProof_53 r t) a := by
  have hw : matrixInProof_473 r t (r + 1) = Matrix.of fun (α l : Fin (r + 1)) => t ^ (α : ℕ) * matrixInProof_53 r t α l := by
    ext i l
    simp only [matrixInProof_473, Matrix.of_apply, matrixInProof_53, if_pos l.2, one_pow, mul_one]
    by_cases hilImpl : (i : ℕ) ≤ l
    · have e : t ^ (l : ℕ) = t ^ (i : ℕ) * t ^ ((l : ℕ) - i) := by rw [← pow_add, Nat.add_sub_cancel' hilImpl]
      rw [e]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show (l : ℕ) < i by omega)]
  rw [hw]
  exact hξ.2.unit _ _ a (fun α => t ^ (α : ℕ)) (addGtSubmoduleSubfield ι m r)
    (isUnitWittVector (by rw [matrixEqOne_9]; exact isUnit_one)) fun α => ht.pow _

end ArtinLSeries.ProjectiveLineCones.IsDenseLamTheory
