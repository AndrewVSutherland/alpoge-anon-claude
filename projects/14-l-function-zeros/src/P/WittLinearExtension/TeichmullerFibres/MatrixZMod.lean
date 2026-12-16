module
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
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
namespace ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

theorem isUnitDet_24 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem isUnitDet_7 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem submoduleIndepToFunGt {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    IsUniformLocal fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (uniqueApplySymmApply e)

theorem revGt {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    IsUniformLocal fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (uniqueApplySymmApply e)

theorem coordGt {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F) (α : Fin (r + 1)) :
    IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

theorem aevalIdentityGt {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (s : ZMod (p ^ n)) :
    IsUniformLocal fun ω => aevalIdentity_6 s (Z ω) :=
  submoduleIndepToFunGt hZImpl (by rw [matrixEqOne_9]; exact isUnit_one)

theorem coneIdentity_18 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) {Y : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hY : IsUniformLocal Y) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a Y = ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun α ω => Y ω α) hY
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [coneInProof_45.spanIdentity_7 _ fun i _ => hmem _ _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (ha _))]
  rfl

theorem transvectionEqUpdate {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem leDefLeRflMem {a : FinSignTypeAttributeData r} (hfaImpl : UnivFilterCondition_2 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ windowRange p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := hfaImpl i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem revInProof_4 {a : FinSignTypeAttributeData r} (hfaImpl : UnivFilterCondition_2 p a) : CastSuccSuccCondition_3 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hfaImpl (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem revInProof_5 {a : FinSignTypeAttributeData r} (hra : CastSuccSuccCondition_3 p a) : UnivFilterCondition_2 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem zModEqCone_2 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (hValueEqZero_28 : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ windowRange p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)), IsUniformLocal G →
      ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        ZeroFreeHalfPlane.Cone.lNeCard S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold ZeroFreeHalfPlane.Cone.lNeCard
    refine spanIdentity fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 S (ha j) β (coordGt hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases hSBound_12 : c γ = 0
    · simp only [hSBound_12, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => hSBound_12 (h ▸ hValueEqZero_28)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : IsUniformLocal fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := submoduleIndepToFunGt hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [transvectionEqUpdate hαγ] using this
    have hsh := ZeroFreeHalfPlane.Cone.updateIdentity S ha hαγ 0 (fun m μ hμ => by simpa using hc γ hSBound_12 m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at hsh
    rw [← hsh, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [hValueEqZero_28]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def matrixZMod_27 (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem matrixZModIdentity_34 (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (matrixZMod_27 T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, matrixZMod_27, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, matrixZMod_27, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem isUnitMatrixZMod_2 {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (hTuImpl : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (matrixZMod_27 T k).det := by
  refine isUnitDet_24 (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrixZMod_27, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [matrixZMod_27, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrixZMod_27, Matrix.of_apply, if_pos hk]
      exact hTuImpl i
    · simp only [matrixZMod_27, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5
