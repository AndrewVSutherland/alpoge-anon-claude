module
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.ArithmeticCondition_122
open MvPolynomial Arithmetic.WittVectorMethod.NumberFieldSide Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Fintype (card)

theorem supportCoeffBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  unfold supportCoeff
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem supportCoeffEqOne_2 {σ : Type} (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold supportCoeff
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem supportCoeffIdentity {σ : Type} (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  unfold supportCoeff
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem supportCoeffLeOne_5 {σ : Type} (i j : σ) : supportCoeff (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold supportCoeff
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem supportCoeffLeCard_3 {ι : Type} [Fintype ι] : supportCoeff (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, supportCoeff (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [supportCoeff]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := supportCoeffBound_3 (X i) (∑ i ∈ s, X i)
      rw [supportCoeffEqOne_2] at this
      omega
  simpa using key Finset.univ

theorem sizeBound_3 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem aLePow_2 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hdegImpl : P.totalDegree ≤ b)
    (hnorm : supportCoeff P ≤ b) : MatrixDerivationCondition X b P :=
  ⟨hdegImpl, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem sizeInProof_2 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : MatrixDerivationCondition X b P) :
    MatrixDerivationCondition X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem sizeDim {L' k k' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (hL : L ≤ L') (hk : L' + dimInProof a k' ≤ L + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeInProof_2 (by have := h.2.2.1; omega) (sizeBound_2 hk) hs)⟩

variable [CharZero F]

theorem cardMembership_4 (hR : CharZeroGermCondition) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.CoeffEvalCondition X L (t i)) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs hALeL hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (aLePow_2 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := sizeBound_4 L; omega))
      (supportCoeffLeCard_3.trans (hι.trans (hALeL.trans (sizeBound_3 L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem dimAeval_2 (hR : CharZeroGermCondition) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (hdegImpl : P.totalDegree ≤ 2) (hnorm : supportCoeff P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.CoeffEvalCondition X L x)
    (hy : 𝒢.CoeffEvalCondition X L y) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs hALeL hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (aLePow_2 hX (hdegImpl.trans (sizeBound_4 L)) (hnorm.trans (sizeBound_4 L)))

theorem dimInProof_12 (hR : CharZeroGermCondition) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.CoeffEvalCondition X L x) (hy : 𝒢.CoeffEvalCondition X L y) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (x - y) := by
  have h := dimAeval_2 hR hs hALeL hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((supportCoeffBound_3 _ _).trans (by simp [supportCoeffEqOne_2, supportCoeffIdentity])) hx hy
  simpa [sub_eq_add_neg] using h

theorem polynomialIdentity_5 (hR : CharZeroGermCondition) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.CoeffEvalCondition X L x) (hy : 𝒢.CoeffEvalCondition X L y) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (x * y) := by
  have h := dimAeval_2 hR hs hALeL hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [supportCoeffLeOne_5]; omega)
    hx hy
  simpa using h

end Arithmetic.V.SharpForm.ArithmeticCondition_122
