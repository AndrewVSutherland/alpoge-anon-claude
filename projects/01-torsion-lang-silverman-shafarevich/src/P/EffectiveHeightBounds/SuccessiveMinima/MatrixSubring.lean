import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix
open scoped Classical

namespace NumberFieldFinitePlaceCondition_17
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def subringInProof_162 (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrixSubring_27 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (subringInProof_162 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma subringEqM (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (subringInProof_162 w).subtype.mapMatrix (matrixSubring_27 w M hM) = M := by
  ext i k; rfl

lemma adjugateLeOne (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← subringEqM w M hM, ← RingHom.map_adjugate]
  exact ((matrixSubring_27 w M hM).adjugate i k).2

lemma matrixNeZero_4 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCondition_4 w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma oneBound_85 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCondition_4 w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugateLeOne w U hU.1 i k

lemma matrixMulVecMem {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ addSubgroupInProof_17 n w) :
    M *ᵥ y ∈ addSubgroupInProof_17 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (subringInProof_162 w).sum_mem fun j _ => (subringInProof_162 w).mul_mem (hM i j) (hy j)

lemma iffOneBoundMulVecMulVec {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : DetCondition_4 w U) {y : Fin n → F} : U *ᵥ y ∈ addSubgroupInProof_17 n w ↔ y ∈ addSubgroupInProof_17 n w := by
  refine ⟨fun h => ?_, matrixMulVecMem hU.1⟩
  have := matrixMulVecMem (oneBound_85 hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrixNeZero_4 hU)),
    one_mulVec] at this

end NumberFieldFinitePlaceCondition_17

open NumberFieldFinitePlaceCondition_17 in
theorem hunitIsUnit : NumberFieldFinitePlaceCondition_17 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (matrixNeZero_4 hU)
  constructor
  · have hpre : addSubgroupInProof_19 w (U * B) = addSubgroupInProof_19 w B := by
      ext a
      simp only [addSubgroupInProof_19, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact iffOneBoundMulVecMulVec hU
    show (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w (U * B)) = (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : addSubgroupInProof_19 w (B * U) = (addSubgroupInProof_19 w B).comap f := by
      ext a
      simp [addSubgroupInProof_19, f, mulVec_mulVec]
    have hint : addSubgroupInProof_17 n w = (addSubgroupInProof_17 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (iffOneBoundMulVecMulVec hU).symm
    show (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w (B * U)) = (addSubgroupInProof_17 n w).relIndex (addSubgroupInProof_19 w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end Arithmetic.FixedDegree
