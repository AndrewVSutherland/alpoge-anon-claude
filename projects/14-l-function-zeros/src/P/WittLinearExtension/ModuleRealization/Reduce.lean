module

public import P.WittLinearExtension.ModuleRealization.PrimeNeZeroCondition2
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubgroupZModCondition_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem finsuppIdentity_41 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) :
    sumMvPolynomial g v = Finsupp.linearCombination (WittVectorSubfieldCarrier p) (fun l => mvPolynomialInProof_30 (g.1 (basisVec l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem valueEqZero_385 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (basisVec l) i = 0) : sumMvPolynomial g v i = 0 := by
  unfold sumMvPolynomial
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvPolynomialInProof_30, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem valueEqZero_338 {a : VectorModPow p m} (ha : a ∈ PrimePowerModules.hyp (1 : stableGLModPow p m) 0) : a 0 = 0 := by
  have hle : PrimePowerModules.hyp (1 : stableGLModPow p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def zModSubfield (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

def existsPresheafStalk : IsUnitRealZMODConditionCarrier p →+ (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).toAddMonoidHom

def reduce (g : stableGLModPow p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVec l)).mapRange (zModSubfield p m) (map_zero _)

theorem wittVectorIdentity_73 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittVectorSubfieldCarrier p)) = zModSubfield p m x := by
  rw [map_natCast, zModSubfield, ZMod.castHom_apply, ZMod.natCast_val]

theorem mvPolynomialEqWittVector_3 (x : WittVectorSubfieldCarrier p) (a : VectorModPow p m) :
    existsPresheafStalk (x • mvPolynomialInProof_30 a) = WittVector.constantCoeff x • a.mapRange (zModSubfield p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittVectorSubfieldCarrier p)) = WittVector.constantCoeff x * zModSubfield p m (a i)
  rw [map_mul, wittVectorIdentity_73]

theorem reduceIdentity_2 (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) : existsPresheafStalk (sumMvPolynomial g v) = reduce g (existsPresheafStalk v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsuppIdentity_41]
  | add v w hvImpl hw =>
    rw [finsuppIdentity_41, map_add, ← finsuppIdentity_41,
      ← finsuppIdentity_41, map_add, hvImpl, hw, map_add, map_add]
  | single l x =>
    rw [sumMvPolynomial, Finsupp.sum_single_index (by rw [zero_smul]), mvPolynomialEqWittVector_3]
    simp [existsPresheafStalk, reduce, Finsupp.linearCombination_single]

theorem reduceEqMapRange (g : stableGLModPow p m) (a : VectorModPow p m) :
    reduce g (a.mapRange (zModSubfield p m) (map_zero _)) = (g.1 a).mapRange (zModSubfield p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hsingle : (Finsupp.single l r : VectorModPow p m) = r • basisVec l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hsingle, map_smul]
    ext i
    simp

theorem injectiveReduce (g : stableGLModPow p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hback : (g⁻¹).1 (g.1 (basisVec l)) = basisVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hsingle : reduce g (Finsupp.single l b) = b • (g.1 (basisVec l)).mapRange (zModSubfield p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hsingle, map_smul, reduceEqMapRange, hback, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem isUnitIffWittVector (x : WittVectorSubfieldCarrier p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem dFunLikeCongrFun (g : stableGLModPow p m) {v : IsUnitRealZMODConditionCarrier p} (hvImpl : v.IsUnitRealZMODConditionCondition) : (sumMvPolynomial g v).IsUnitRealZMODConditionCondition := by
  obtain ⟨l, hl⟩ := hvImpl
  have hNeInProof : existsPresheafStalk v ≠ 0 := fun h =>
    (isUnitIffWittVector _).1 hl (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  have hne' : existsPresheafStalk (sumMvPolynomial g v) ≠ 0 := by
    rw [reduceIdentity_2]
    exact fun h => hNeInProof (injectiveReduce g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnitIffWittVector _).2 (by simpa [existsPresheafStalk] using hi)⟩

end PrimeSubgroupZModCondition_2

open PrimeSubgroupZModCondition_2 in
theorem submoduleSubfieldSubgroupZMod : PrimeSubgroupZModCondition_2 := by
  intro p _ m g v i hv0Impl _ algebraMapInProof_147 hvImpl
  refine ⟨valueEqZero_385 g v 0 fun l hl => ?_, dFunLikeCongrFun g hvImpl,
    valueEqZero_385 g v i, fun c => ?_⟩
  · have hAlgebraMapNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hv0Impl
    have hmem : basisVec l ∈ PrimePowerModules.hyp (1 : stableGLModPow p m) 0 := Submodule.subset_span ⟨l, hAlgebraMapNeZero, rfl⟩
    refine valueEqZero_338 ?_
    rw [← algebraMapInProof_147]
    exact Submodule.mem_map_of_mem hmem
  · simp only [finsuppIdentity_41, map_smul]

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
