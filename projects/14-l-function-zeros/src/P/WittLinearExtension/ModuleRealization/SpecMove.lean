module

public import P.WittLinearExtension.ModuleRealization.LamSubmoduleCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MvPolynomialEqAeval
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ZModOnePoint
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def existsPresheafStalk (v : IsUnitRealZMODConditionCarrier p) : ℕ →₀ PrimeFieldClosure p := v.mapRange WittVector.constantCoeff (map_zero _)

private def mvPolynomialValuation (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

private def subfieldInProof_79 (g : stableGLModPow p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVec l)).mapRange (mvPolynomialValuation p m) (map_zero _)

private theorem subfieldIdentity_9 (x : ZMod (p ^ (m + 1))) : mvPolynomialValuation p m x = (x.val : PrimeFieldClosure p) := by
  rw [mvPolynomialValuation, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem subfieldEqMapRange (g : stableGLModPow p m) (a : VectorModPow p m) :
    subfieldInProof_79 g (a.mapRange (mvPolynomialValuation p m) (map_zero _)) = (g.1 a).mapRange (mvPolynomialValuation p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, subfieldInProof_79, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : VectorModPow p m) = c • basisVec l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem subfieldEqX (g : stableGLModPow p m) (x : ℕ →₀ PrimeFieldClosure p) : subfieldInProof_79 g⁻¹ (subfieldInProof_79 g x) = x := by
  have : (subfieldInProof_79 g⁻¹).comp (subfieldInProof_79 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : subfieldInProof_79 g (Finsupp.single l c) = c • (g.1 (basisVec l)).mapRange (mvPolynomialValuation p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, subfieldEqMapRange]
    have : (g⁻¹).1 (g.1 (basisVec l)) = basisVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) => f x) this

private theorem reduceIdentity_2 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) : existsPresheafStalk (sumMvPolynomial g v) = subfieldInProof_79 g (existsPresheafStalk v) := by
  unfold existsPresheafStalk
  rw [subfieldInProof_79, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    sumMvPolynomial]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mvPolynomialInProof_30, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, subfieldIdentity_9]

private theorem iffWittVectorConstantCoeff (v : IsUnitRealZMODConditionCarrier p) : v.IsUnitRealZMODConditionCondition ↔ existsPresheafStalk v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PrimeFieldClosure p)).ne_zero
    exact this (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [existsPresheafStalk] using hl)⟩

private theorem dFunLikeCongrFun (g : stableGLModPow p m) {v : IsUnitRealZMODConditionCarrier p} (hvImpl : v.IsUnitRealZMODConditionCondition) : (sumMvPolynomial g v).IsUnitRealZMODConditionCondition := by
  rw [iffWittVectorConstantCoeff] at hvImpl ⊢
  intro h
  rw [reduceIdentity_2] at h
  exact hvImpl (by rw [← subfieldEqX g (existsPresheafStalk v), h, map_zero])

private theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matrixInProof_57 A k ≠ 0 := Nat.succ_ne_zero _

private theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matrixInProof_57 A k) = r k := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply, (matrixInProof_57 A).injective.eq_iff]

private theorem valueEqZero_178 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ k, matrixInProof_57 A k ≠ l) :
    finsuppSingle_7 r l = 0 := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]

private theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODConditionCondition := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨matrixInProof_57 A k, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem powDvdZMod_2 (n : ℤ) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) - (n : WittVectorSubfieldCarrier p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : WittVectorSubfieldCarrier p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : WittVectorSubfieldCarrier p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem submoduleSubfieldIdentity_7 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (basisVec (matrixInProof_57 A γ) : VectorModPow p m)) (matrixInProof_57 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (matrixInProof_57 A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem submoduleSubfieldEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, matrixInProof_57 A β ≠ l) :
    (∑ γ, c γ • (basisVec (matrixInProof_57 A γ) : VectorModPow p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem finsuppSingleEqMvPolynomial (g : stableGLModPow p m) {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) :
    sumMvPolynomial g (finsuppSingle_7 r) = ∑ k, r k • mvPolynomialInProof_30 (g.1 (basisVec (matrixInProof_57 A k))) := by
  rw [sumMvPolynomial, finsuppSingle_7, ← Finsupp.sum_finsetSum_index (h := fun l x => x • mvPolynomialInProof_30 (g.1 (basisVec l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section PhaseMapZeroEvenPhaseData
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : stableGLModPow p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (basisVec (matrixInProof_57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (basisVec (matrixInProof_57 A' β) : VectorModPow p m))
include hg

private theorem finsuppSingleEqZero (r : A → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ β, matrixInProof_57 A' β ≠ l) : sumMvPolynomial g (finsuppSingle_7 r) l = 0 := by
  rw [finsuppSingleEqMvPolynomial, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, mvPolynomialInProof_30, Finsupp.mapRange_apply, hg, submoduleSubfieldEqZero_3 _ hl]
  simp

private theorem finsuppSingleRealZMODCondition (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) :
    (sumMvPolynomial g (finsuppSingle_7 (w α))).RealZMODCondition (m + 1) (finsuppSingle_7 ((w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) α)) := by
  intro l
  by_cases hl : ∃ β, matrixInProof_57 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [finsuppFinsetSumApplyEq, Matrix.mul_apply, finsuppSingleEqMvPolynomial, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mvPolynomialInProof_30, Finsupp.mapRange_apply, hg, submoduleSubfieldIdentity_7, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (powDvdZMod_2 _) _
  · simp only [not_exists] at hl
    rw [finsuppSingleEqZero g L hg _ hl, valueEqZero_178 _ hl, sub_zero]
    exact dvd_zero _
end PhaseMapZeroEvenPhaseData

theorem specMove : LamSubmoduleCondition_8 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  obtain ⟨g, g0Impl, submoduleInProof_71, hg⟩ := names p m Z L hZImpl hLogDerivIdealSheafIterateLePow
  have image : ∀ k, moveVar (actInProof_4 m Z) (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, isHomogeneousIdentity, ResidueGeometry.SupportSingleSubsetIsDenseTheory.fromBlocksIdentity_3]
    funext ω
    simp only [moveVar, Function.comp_apply, ResidueGeometry.natDegreeNeEval]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZImpl β]
    rfl
  unfold actSpan
  rw [ResidueGeometry.spanIdentity_2, ResidueGeometry.spanIdentity_2]
  refine congrArg _ (funext fun α => ?_)
  rw [ResidueGeometry.spanIdentity_2, ResidueGeometry.spanIdentity_2]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hv0Impl : finsuppSingle_7 (w α) 0 = 0 := valueEqZero_178 _ matrixNeZero_5
  have hvU := coeffNeZero_3 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, finsuppSingle_7 (w α) l ≠ 0 →
      moveVar (actInProof_4 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec l : VectorModPow p m)) =
        moveVar (actInProof_4 m Z) (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, matrixInProof_57 A k = l := by
      by_contra hn
      exact hl (valueEqZero_178 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLogDerivIdealSheafIterateLePow k, image k]
  rw [move p W D S U lam m hU hI ok R (actInProof_4 m Z) _ g (finsuppSingle_7 (w α)) _ hv0Impl hvU hj g0Impl submoduleInProof_71 compat,
    R.Λ.congr _ _ _ (finsuppSingleEqZero g L hg _ matrixNeZero_5) (valueEqZero_178 _ matrixNeZero_5)
      (dFunLikeCongrFun g hvU) hj (finsuppSingleRealZMODCondition g L hg w α)]

end ArtinLSeries.WittLinearExtension.ModuleRealization
