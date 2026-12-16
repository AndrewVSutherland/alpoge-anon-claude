module

public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.GamSum
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.WittLinearExtension.TeichmullerWords.IsUnitEqMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory.SumPiEquivProdPiMinLeMinRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ)

namespace NsmulLeNsmulLeftCoeCastSuccTheory

theorem encodeBoundGt : IsUniformLocal (fun ω α => encodeBound (p := p) (m := m) ι r α ω) := by
  have h := matrixZModZModGt (p := p) (m := m) (ι := ι) (1 : stableGLModPow p m) (r + 1)
  simpa [encodeBound, ResidueGeometry.column] using h

theorem coneEqGam_2 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) =
      gam_2 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [gam_2, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem antitoneConditionGt (k : Fin (r + 1) → ℕ) (n : ℕ) :
    AntitoneCondition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem coneGt_3 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) :
    MeasurableConditionCondition n (fun i => k i • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) := by
  rw [coneEqGam_2 k n U]
  exact MeasureTheoryBigOperatorsTheory.gam_7 (antitoneConditionGt _ _) hU hUI

theorem gamIdentity_50 (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    gam_2 y U + coneInProof_6 r n (gam U) ∘ Fin.rev = gam_2 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [gam_2, coneInProof_6, Pi.add_apply, Function.comp_apply, Pi.smul_apply, ZeroFreeHalfPlane.Cone.coneInProof_2, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem antitoneConditionGtAdd {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : AntitoneCondition n y) :
    AntitoneCondition n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem gamGtAdd {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : AntitoneCondition n y) (hgy : CastSuccSuccCondition_2 p (gam U) (gam_2 y U)) :
    CastSuccSuccCondition_3 p (gam_2 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [gam_2, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * gam U μ
          = y i.castSucc j * gam U μ + ((i : ℕ) : ℝ≥0) * gam U μ := by ring
      _ ≤ (y i.succ j * gam U μ + gam U μ) + ((i : ℕ) : ℝ≥0) * gam U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * gam U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end NsmulLeNsmulLeftCoeCastSuccTheory

theorem coneRevGtEncodeBound_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y)
    (hfy : UnivFilterCondition_2 p (gam_2 y U)) (hgy : CastSuccSuccCondition_2 p (gam U) (gam_2 y U)) :
    coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) ⊞₂
        coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0 =
      coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) 1 ⊞₂
        coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) (fun ω α => encodeBound (m := m) ι r α ω) 0 := by
  classical
  set Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => encodeBound (m := m) ι r α ω with spaceInProof_38
  have hZImpl : IsUniformLocal Z := NsmulLeNsmulLeftCoeCastSuccTheory.encodeBoundGt ι
  have measurableSetInProof_34 : MeasurableSet U := hU.measurableSet
  have submoduleMatrix_214 : MeasurableConditionCondition (m + 1) (gam_2 y U) := MeasureTheoryBigOperatorsTheory.gam_7 hy measurableSetInProof_34 hUI
  have hUT : MeasurableConditionCondition (m + 1) (coneInProof_6 r (m + 1) (gam U)) :=
    NsmulLeNsmulLeftCoeCastSuccTheory.coneGt_3 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) measurableSetInProof_34 hUI
  have hfU : UnivFilterCondition_2 p (coneInProof_6 r (m + 1) (gam U)) := by
    intro i j μ _
    simp only [coneInProof_6, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have hConeEqRev : MeasurableConditionCondition (m + 1) (coneInProof_6 r (m + 1) (gam U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have hGamEqRev : MeasurableConditionCondition (m + 1) (gam_2 y U ∘ Fin.rev) := fun i => submoduleMatrix_214 (Fin.rev i)
  have hbeqImpl := NsmulLeNsmulLeftCoeCastSuccTheory.gamIdentity_50 y (m + 1) U
  have hEqInProof_35 := MeasureTheoryBigOperatorsTheory.gam_7 (NsmulLeNsmulLeftCoeCastSuccTheory.antitoneConditionGtAdd hy) measurableSetInProof_34 hUI
  have depGt_2 : CastSuccSuccCondition_3 p _ := NsmulLeNsmulLeftCoeCastSuccTheory.gamGtAdd hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, hOfComplex_6, hT₂, hOfComplex_8⟩ :=
    CompEqSumLeftCoeffXAddCPowTheory.isUnitEqMatrix_2 (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have hAddLeZ_2 : IsUniformLocal fun ω => C *ᵥ Z ω := PrimeCharPCondition_5.submoduleIndepToFunGt hZImpl hC
  have hRevIdentity_3 : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, matrixEqOne_7]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have hAevalIdentityIdentity_4 : (fun ω => aevalIdentity_6 ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [aevalIdentity_6]
  have finiteIndexInProof_38 : (fun ω => aevalIdentity_6 ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [aevalIdentity_6, matrixEqOne_7]
  have hL : coneRev_2 S (m + 1) (gam_2 y U) Z ⊞₂ coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) Z 0 =
      ZeroFreeHalfPlane.Cone.lNeCard S (m + 1) (gam_2 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold coneRev_2 coneAevalIdentity
    rw [finiteIndexInProof_38, PrimeCharPCondition_5.coneIdentity_18 (S := S) hGamEqRev hZImpl, PrimeCharPCondition_5.coneIdentity_18 (S := S) hUT hZImpl,
      show (gam_2 y U ∘ Fin.rev) ∘ Fin.rev = gam_2 y U by funext i; simp,
      ← ZeroFreeHalfPlane.Cone.addIdentity_18 (S := S) submoduleMatrix_214 hConeEqRev (PrimeCharPCondition_5.revGt hZImpl), hbeqImpl, hRevIdentity_3]
    exact coneIdentity_22 (S := S) hEqInProof_35 depGt_2 hT₂ hOfComplex_8 hAddLeZ_2
  have hR : coneAevalIdentity S (m + 1) (gam_2 y U) Z 1 ⊞₂ coneAevalIdentity S (m + 1) (coneInProof_6 r (m + 1) (gam U)) Z 0 =
      ZeroFreeHalfPlane.Cone.lNeCard S (m + 1) (gam_2 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold coneAevalIdentity
    rw [finiteIndexInProof_38, PrimeCharPCondition_5.coneIdentity_18 (S := S) hUT hZImpl, hRevIdentity_3,
      coneIdentity_22 (S := S) hConeEqRev (PrimeCharPCondition_5.revInProof_4 hfU) hT₂ hOfComplex_8 hAddLeZ_2, hAevalIdentityIdentity_4,
      coneIdentity_23 (S := S) submoduleMatrix_214 hfy hT₁ hOfComplex_6 hAddLeZ_2, ← ZeroFreeHalfPlane.Cone.addIdentity_18 (S := S) submoduleMatrix_214 hConeEqRev hAddLeZ_2, hbeqImpl]
  rw [hL, hR]

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory.SumPiEquivProdPiMinLeMinRightTheory
