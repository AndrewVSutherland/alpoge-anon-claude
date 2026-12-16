module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AlgebraicIndependentGt
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.MvPolynomialDistinct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.PairForm.PosMatrixSubData

private theorem polynomialMemO {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : MvPolynomialDenCondition r p γ K)
  {F : Type} [Field F] (z : Arithmetic.V.PointImpl K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (coeffInProof_62 : ∀ i, (X.W i)⁻¹ ∈ z.A) (hvalImpl : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA coeffInProof_62 hvalImpl

theorem inrEq (l : Fin (r + 1)) : z.val (X.submonoidEndRes l) = x l := hvalImpl (.inr l)

theorem ratFuncMembership (b l : Fin (r + 1)) : X.matrixIdentity_3 b l ∈ z.A := by
  rw [matrixIdentity_3, div_eq_mul_inv]; exact mul_mem (hA _) (coeffInProof_62 _)

theorem mvPolynomialIsHomogeneousXMem (b l : Fin (r + 1)) : z.val (X.matrixIdentity_3 b l) = pairInProof_8 x b l := by
  rw [matrixIdentity_3, div_eq_mul_inv, submonoidEndRes, submonoidEndRes, algebraMapInProof_2 z (hA (.inr l)) (coeffInProof_62 (.inr b)), hvalImpl (.inr l), pairInProof_8, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.submonoidEndRes b = 0
  · have hxb : x b = 0 := by rw [← X.inrEq z hA coeffInProof_62 hvalImpl, hb, valueEqZero_2]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, valueEqZero_2, hxb, inv_zero]
    rfl
  · rw [(eqOrNeInvZeroEq z (hA _) (coeffInProof_62 _) hb).1, hvalImpl (.inr b)]
    rfl

theorem symbolGtZero (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.sizeZMod b ε l ∈ z.A := by
  unfold sizeZMod; split_ifs
  · exact add_mem (one_mem _) (X.ratFuncMembership z hA coeffInProof_62 hvalImpl b l)
  · exact X.ratFuncMembership z hA coeffInProof_62 hvalImpl b l

theorem sizeZModEqValuationIdentity (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.sizeZMod b ε l) = X.pairInProof_9 x b ε l := by
  unfold sizeZMod pairInProof_9; split_ifs
  · rw [addNePadicValRat z (one_mem _) (X.ratFuncMembership z hA coeffInProof_62 hvalImpl b l), valuationEqOne, X.mvPolynomialIsHomogeneousXMem z hA coeffInProof_62 hvalImpl]
  · exact X.mvPolynomialIsHomogeneousXMem z hA coeffInProof_62 hvalImpl b l

theorem expBoundMembership (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.expBound b ε l ∈ z.A := by
  unfold expBound; split_ifs
  · exact one_mem _
  · exact X.symbolGtZero z hA coeffInProof_62 hvalImpl b ε l

theorem expBoundIdentity_11 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.expBound b ε l) = X.valuationConditionNeZero x b ε l := by
  unfold expBound valuationConditionNeZero; split_ifs
  · exact valuationEqOne z
  · exact X.sizeZModEqValuationIdentity z hA coeffInProof_62 hvalImpl b ε l

theorem rangeNonneg (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine polynomialMemO z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.ratFuncMembership z hA coeffInProof_62 hvalImpl b j

theorem coeffEqFilterRange (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.filterRange c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.matrixIdentity_3 b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.ratFuncMembership z hA coeffInProof_62 hvalImpl b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.matrixIdentity_3 b) a)) = Sum.elim c (pairInProof_8 x b) := by
    funext a
    rcases a with j | j
    · exact hvalImpl (.inl j)
    · exact X.mvPolynomialIsHomogeneousXMem z hA coeffInProof_62 hvalImpl b j
  rw [coeff, (mvPolynomialIdentity_3 z _ hm _).2, filterRange, he]

theorem fieldIdentityIdentity_4 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.fieldIdentity b ε φ a) = X.frameInProof_43 c x b ε φ a := by
  rcases a with j | t
  · exact hvalImpl (.inl j)
  · exact X.sizeZModEqValuationIdentity z hA coeffInProof_62 hvalImpl b ε (φ t)

theorem filterRangeGtFieldIdentity (hX : X.OrderReductionHypotheses g) {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial)
    (hJImpl : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.filterRange c x b (X.J s t) (φ t) * X.valuationConditionNeZero x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity b ε φ)) := by
  have hValueNeZero_22 : X.submonoidEndRes b ≠ 0 := fun h => hb (by rw [← X.inrEq z hA coeffInProof_62 hvalImpl, h, valueEqZero_2])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.expBound b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.rangeNonneg z hA coeffInProof_62 hvalImpl _ _ _) (X.expBoundMembership z hA coeffInProof_62 hvalImpl _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.coeffGtFieldIdentity hX hderImpl b hValueNeZero_22 ε s, algebraMapEqSum z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (hJImpl (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [algebraMapInProof_2 z (mul_mem (hP φ) hU) (hJImpl (b, ε, φ)), algebraMapInProof_2 z (hP φ) hU,
    prodIdentity_4 z _ _ fun t => mul_mem (X.rangeNonneg z hA coeffInProof_62 hvalImpl _ _ _) (X.expBoundMembership z hA coeffInProof_62 hvalImpl _ _ _),
    prodIdentity_4 z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [algebraMapInProof_2 z (X.rangeNonneg z hA coeffInProof_62 hvalImpl _ _ _) (X.expBoundMembership z hA coeffInProof_62 hvalImpl _ _ _),
      X.coeffEqFilterRange z hA coeffInProof_62 hvalImpl, X.expBoundIdentity_11 z hA coeffInProof_62 hvalImpl]
  · exact Finset.prod_congr rfl fun j _ => hvalImpl _

end Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
