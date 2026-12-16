module
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.TransvectionMulApplyOfNeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

def matrixZMod_30 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem transvectionCastSucc (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem matrixZModEqTransvection {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    matrixZMod_30 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * matrixZMod_30 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [matrixZMod_30, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [matrixZMod_30, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem matrixZModEqOne_3 : matrixZMod_30 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [matrixZMod_30]
  · simp [matrixZMod_30, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem matrixZModEqZMod_2 (s : ZMod (p ^ n)) : matrixZMod_30 (matrixInProof_53 r s) = matrixInProof_53 r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [matrixZMod_30, matrixInProof_53, Matrix.of_apply]
  ring

theorem coneIdentity_89 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hia : CastSuccSuccCondition p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hG : IsUniformLocal G) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      ZeroFreeHalfPlane.Cone.lNeCard S n a G := by
  have hNeInProof : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := ZeroFreeHalfPlane.Cone.updateIdentity S ha hNeInProof 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [transvectionEqUpdate hNeInProof] using h

theorem zModEqCone {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hia : CastSuccSuccCondition p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal G →
      ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => matrixZMod_30 M *ᵥ G ω) = ZeroFreeHalfPlane.Cone.lNeCard S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal G →
        ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => matrixZMod_30 (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          ZeroFreeHalfPlane.Cone.lNeCard S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(transvectionCastSucc i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : IsUniformLocal fun ω => matrixZMod_30 M *ᵥ G ω := by
      refine submoduleIndepToFunGt hG (isUnitDet_7 (fun j l h => ?_) fun j => ?_)
      · simp only [matrixZMod_30, Matrix.of_apply, hu h, mul_zero]
      · simp [matrixZMod_30, hd j]
    rw [matrixZModEqTransvection hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [coneIdentity_89 S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem isUnitSubmatrix_2 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem isUnitZMod {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem matrixNonneg_31 {A : FinSignTypeAttributeData r} (hA : MeasurableConditionCondition n A) {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F)
    {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n A F) u := by
  rw [matrixIdentity]
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (matrixBound_2 u _ _)
  rw [matrixIdentity]
  exact ZeroFreeHalfPlane.Cone.valuePos_11 S (hA α) (coordGt hF α) hu

end ArtinLSeries.ProjectiveLineCones.TransvectionMulApplyOfNeTheory
