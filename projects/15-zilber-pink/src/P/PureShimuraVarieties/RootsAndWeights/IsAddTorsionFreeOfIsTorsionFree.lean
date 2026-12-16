import P.SpecialClosureComplexity.Eigenspaces.BaseSupportEquivBaseSupp
import P.PureShimuraVarieties.RootsAndWeights.LieSpanInductionLieDef

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix PureShimura.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {ϖ m v : ι → ℤ}

theorem singleInProof_33 (h : SubmonoidMatrixSubmoduleIdealData Aᵀ v) (i : ι) : SubmonoidMatrixSubmoduleIdealData Aᵀ (v - Pi.single i ((A *ᵥ v) i)) := by
  obtain ⟨j, m, o, rfl⟩ := h
  exact ⟨j, _, o.s m i, by rw [sub_sub, vecMul_transpose, mulVec_sub, mulVec_single_one]; rfl⟩
theorem singleIdentity_24 (v w : ι → ℤ) (i : ι) : v ⬝ᵥ (w - Pi.single i (w i) ᵥ* A) = (v - Pi.single i ((A *ᵥ v) i)) ⬝ᵥ w := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_comm v (_ ᵥ* A), ← dotProduct_mulVec, single_dotProduct, single_dotProduct,
    mul_comm]
theorem zeroVecMulSubZero (h : TwoNegCondition_2 Aᵀ ϖ) (o : SingleLieSubalgebraCases A ϖ m) : TwoNegCondition_2 Aᵀ (ϖ - m ᵥ* A) := by
  induction o with
  | z => rwa [zero_vecMul, sub_zero]
  | s m i _ ih => exact fun v k => by rw [add_vecMul, ← sub_sub, singleIdentity_24]; exact ih _ (singleInProof_33 k i)
theorem normLeR_2 (h : TwoNegCondition_2 Aᵀ ϖ) (o : SingleLieSubalgebraCases A ϖ m) (i : ι) : |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have := zeroVecMulSubZero h o _ ⟨i, 0, .z, rfl⟩
  rwa [sub_zero, single_dotProduct, one_mul] at this
theorem rangeLePow_2 (d : A.det ≠ 0) (h : TwoNegCondition_2 Aᵀ ϖ) : ∃ s : Finset (ι → ℤ), (∀ m, m ∈ s ↔ SingleLieSubalgebraCases A ϖ m) ∧
    (∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s) ∧ ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have f : {m | SingleLieSubalgebraCases A ϖ m}.Finite := ((Set.finite_Icc (-1 : ι → ℤ) 1).preimage (f := fun m => ϖ - m ᵥ* A) fun a _ b _ e =>
    sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).subset fun m o =>
      ⟨fun i => (abs_le.1 (normLeR_2 h o i)).1, fun i => (abs_le.1 (normLeR_2 h o i)).2⟩
  exact ⟨f.toFinset, fun _ => f.mem_toFinset, fun m o i => f.mem_toFinset.2 (SingleLieSubalgebraCases.s m i (f.mem_toFinset.1 o)),
    fun m o => normLeR_2 h (f.mem_toFinset.1 o)⟩

theorem isAddTorsionFreeOfIsTorsionFree : CharZeroCardCondition := fun 𝔤 _ _ _ _ H r b ϖ h => by
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  have d : b.A.det ≠ 0 := nondegenerate_iff_det_ne_zero.1 b.nondegen
  obtain ⟨s, a, ratFuncEqTop, valuationLePow⟩ := rangeLePow_2 d h.2
  obtain ⟨ρ, p, q, -⟩ := ValuationSubmonoidCondition.mulEqZero_4 (e := b.e) (f := b.f) ⟨fun i j => by rw [(b.sl2 j).lie_e_f, b.lie_h_e], fun i j => by
    rw [(b.sl2 j).lie_e_f, b.lie_h_f], b.lie_e_f_ne⟩ d b.A_diag_eq_two (fun i => (b.sl2 i).e_ne_zero)
    (matrixGt_14 b.A_diag_eq_two (diagonalStrictBound b).1 ratFuncEqTop valuationLePow) matrixIdentity_163 fun x => ⟨x, b.span_ef.ge trivial, by rw [sub_self]; exact zero_mem _⟩
  exact ⟨s, ρ, a, p, fun i => ⟨(q i).1, by rw [(q i).1, (q i).2]⟩⟩
end PureShimura.LT.M
