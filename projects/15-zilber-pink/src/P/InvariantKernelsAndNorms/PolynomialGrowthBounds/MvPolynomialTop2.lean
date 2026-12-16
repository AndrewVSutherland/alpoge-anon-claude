import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.IsMaximalIffAlgebraMap
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Uncurry
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData)
open N.A (matrixInProof_56 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval)
open scoped N.endInProof
theorem mvPolynomialTop_25 (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) : MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ (B : ℕ) (α : Fin 2 → FlipCondition D.n ℚ) x, 0 < B → (∀ i, D.subsemiringDep D (α i) ∧ DenMatrixCondition B (α i) ∧
    aevalIff_2 (α i) x = x) → SecNilIsNilpotentSecData D B x → ∃ v a : Fin D.n → MatrixMvPolynomialCondition D.n ℤ, (∀ j, (∀ i, matrixInProof_6 (α i) *ᵥ cardIdentity_2 (v j) = cardIdentity_2 (v j) ∧
      matrixInProof_6 (α i) *ᵥ cardIdentity_2 (a j) = cardIdentity_2 (a j)) ∧ instValuationSubringMax D x (cardIdentity_2 (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, matrixInProof_6 (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ cardIdentity_2 (a j) = 0) ∧ ((∀ j, ad D.L ℝ (cardIdentity_2 (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => cardIdentity_2 (a j))) := fun n => by
  obtain ⟨c, w⟩ := mvPolynomialTop_6 w n
  obtain ⟨c1, z1Impl⟩ := matrixSubring_6 z n 4
  obtain ⟨c2, z2Impl⟩ := matrixSubring_6 z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x constantZeroImpl h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have b1Impl : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZeroImpl
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := addBound_2 S.1
  choose q q0 q1Impl totalDegreeIffEval using fun i => (h i).2.1
  let A : Fin 2 → MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := fun i => (q i : ℝ) • ((matrixInProof_6 (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ matrixInProof_6 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (matrixInProof_6 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (elimInProof_5 P j) ∈ laurentSeries D.n ∧ matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D x) (A i (elimInProof_5 P j)) (A i (elimInProof_5 P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (matrixInProof_6 (α i) *ᵥ elimInProof_5 P j - elimInProof_5 P j) ∈ _ ∧ matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D x) ((q i : ℝ) • (matrixInProof_6 (α i) *ᵥ elimInProof_5 P j - elimInProof_5 P j)) ((q i : ℝ) • _) ≤ _
    have := idealIdentityMulVecMulVecEq (subringMatrix_3 (h i).1).1 x (elimInProof_5 P j) (elimInProof_5 P j)
    have a := linearMapAddApply t (S.ackMembership j) (S.ackMembership j)
    rw [show matrixInProof_6 (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (elimInProof_5 P j) ▸ sub_mem (matrixMemLaurentSeries (totalDegreeIffEval i) (elimMemLaurentSeries j)) (laurentSeriesMembership_2 ⟨q i, rfl⟩ (elimMemLaurentSeries j)), (matrixIdentity_39 _ _).trans_le
      ((forallFinTwoSignIdentityMap t (powBoundInProof_67 t (q i).cast_nonneg ((Nat.cast_le.2 (q1Impl i)).trans tb)) ((C.matrixGt_4 _ _).trans
        (by linarith [linearMapAddApply t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := z1Impl D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := z2Impl D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (idealBound t (by omega))⟩, fun j i => ⟨laurentSeriesMembership (v1 j).1 (elimMemLaurentSeries i),
      (C.mvPowerSeriesDvdDiagonal _ _).trans ((forallFinTwoSignIdentityMap t (v1 j).2.1 (S.ackMembership i) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))⟩⟩)
  choose v' hvImpl using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => cardIdentity_2 (v' j)) = v := funext hvImpl
  obtain rfl : (fun j => cardIdentity_2 (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (matrixIdentity_37 _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [mulVecDotProductEq, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (cardIdentity_2 (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (mulVecDotProductEq _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end PureShimura.InvariantKernel.U
