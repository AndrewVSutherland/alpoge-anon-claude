import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IhaIsNilpotent
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (MatrixMvPolynomialCondition n K)) (H : MatrixMvPolynomialCondition n K)
variable {c V H}
end
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [PureShimuraBounds.T.Sc] {S : PureShimuraBounds.T.EncArrTopEncData} {i : ℕ} (c g k : ℕ) [PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    PureShimuraBounds.T.Bd S (PureShimuraBounds.T.subringInProof_5 (ihaInProof c g k)) i := subringInProof_193 (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [ihaInProof, Function.iterate_succ_apply', ← ihaInProof, ihaInProof_2, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem etaleCoordinatesMax [PureShimuraBounds.T.Sc] (hG : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) (hE : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4 := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  obtain ⟨etaleCoordinates, hCE⟩ := hE c
  refine ⟨max (1 + RangeStepCondition_2 + ihaInProof c RangeStepCondition_2 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b hok V h r hz hh hV hDistLeMul h0 hr
  have hb := oneLeB_2 L v hok
  have hz' := eqTopIffISup L hz
  have hHV : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [PureShimura.L.matrixMapNegEq, Matrix.neg_mulVec]; exact V.neg_mem (hV h hDistLeMul x hx)
  have hAdjoinMembership_4 := inclInProof_2 n L K v b hok (-h) hz' (subringInProof_153 v hh)
  obtain ⟨hIdealIdentityNotMem, -, -⟩ := hCE n L K v b hok
  refine ⟨fun m hm hMLeR_2 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, hs2Impl, hEquivIdentity⟩ := prodIdentity_96 L v hok hV hz' hHV hAdjoinMembership_4 h0 hr hm hMLeR_2
    exact ⟨s.prod, ⟨s, hs1.le, rfl, subringInProof_186 L v hs2Impl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, hEquivIdentity⟩
  obtain ⟨s, hs1, rfl, hs2Impl⟩ := hu
  have hs2' : SubringMatrixCondition_10 L v V (-h) r s := hs2Impl
  have hinv : SubringMatrixCondition_10 L v V (-h) r (s.map (·⁻¹)).reverse := reverseInProof L v hs2'
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨prodMemSubgroup L v hs2', ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => prodMemSub_2 L v hz' hs2' hy, ?_⟩
  · refine matrixInProof_493 v (matrixProd L v hz' hok h0 hr hs2') (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => prodMemV L v hV hz' hs2' hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact prodMemV L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : SubringMatrixCondition_10 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ subgroupInProof_27 L K :=
        (subgroupInProof_27 L K).mul_mem ((subgroupInProof_27 L K).inv_mem (prodMemSubgroup L v hs2')) (prodMemSubgroup L v hs'')
      have hm : PureShimura.L.MvPolynomialIsHomogeneousCondition L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (hIdealIdentityNotMem hmem).1).1
      refine wEqOne_2 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := prodMemSub_2 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact prodMemSub_2 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact prodMemSub_2 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (iSupMonoLe_2 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end PureShimura.AdicIndexBounds
