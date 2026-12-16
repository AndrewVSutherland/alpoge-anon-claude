module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.RecZModLab
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialEqAeval

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
variable {H : PostCarrier_2} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def prodIdentity_3 {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem elimInr_58 (A B C : subringInProof_5 H K) : (A ⊞ B ⊞ C).MeasureSubgroupEquivCondition (B ⊞ A ⊞ C) := by
  refine MeasureSubgroupEquivCondition.iteMulIteNeRightIff prodIdentity_3 prodIdentity_3 ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : subringInProof_5 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (existsMatrixDiagonal (Fin n) A ⊞ C) (existsMatrixDiagonal (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((MeasureSubgroupEquivCondition.iteMulIteNeRightIff (A := existsMatrixDiagonal (Fin 0) A) (B := existsMatrixDiagonal (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).elimSumSumType C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.mulOneInProof A hn hG).mulOneInProof_2 (elimInr_58 _ _ _) hn hG).trans
      (h₁.mulOneInProof (existsMatrixDiagonal (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((iteCongrPropext A e e.injective).elimSumSumType C).oneMulZeroLeOne
      (((elimInl_7 A).elimSumSumType C).oneMulZeroLeOne ((equivSumAssoc _ _ _).oneMulZeroLeOne ?_ hG) hG) hG
    exact (((L.mulOneInProof_2 (elimInr_58 _ _ _) hm hG).mulOneInProof_2 (equivSumAssoc_2 _ _ _) hm hG).mulOneInProof_2
      ((elimExacts (J := Fin n) B).elimSumSumType C) hm hG).mulOneInProof_2
      ((iteCongrPropext B e.symm e.symm.injective).elimSumSumType C) hm hG

variable [Nonempty K] {Y : subringInProof_5 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem sLeStep (k₀ : K) (hY : (submoduleMembership_2 H K).MeasureSubgroupEquivCondition Y)
    (hg : Y.ex F h h h ≤ (Y.intermediateFieldGt J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (addBound_20 R G ^ 2) (submoduleMembership_2 H K ⊞ (Y.intermediateFieldGt J).symDistinct K)
      ((Y.intermediateFieldGt J ⊞ (mvPolynomialEqAeval H k₀ g).symDistinct K) ⊞ (Y.intermediateFieldGt J).symDistinct K) := by
  have hP : (Y.recZMod h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (weierstrassCurveSubmodule.recInProof_4 a b k₀ H.blank)
    simpa [submoduleMembership_2, h1] using hT k₀ () k₀ H.blank
  have hvImpl : Y.ex F h h h ≤ (Y.intermediateFieldGt J ⊞ mvPolynomialEqAeval H k₀ g).ex F h h h := by
    have := addBound_160 F (s := h) (Y.intermediateFieldGt J) (mvPolynomialEqAeval H k₀ g) hh le_rfl
    rw [evalNeZero_6 F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * addBound_20 R G ^ 2 := by positivity
  rw [← one_mul (addBound_20 R G ^ 2)]
  exact (hY.elimSumSumType _).oneMulZeroLeOne ((((((valuationBound_3 Y J hG).trans
    ((addBoundSymDistinct F hP hvImpl hG hh hR hd).elimSumSumType (Y.intermediateFieldGt J) (sq_nonneg _)
    hG) zero_le_one).mulOneInProof_2 ((symDistinct_2 _ _).elimSumSumType _) hp hG).mulOneInProof_2 (swapLeRfl _ _) hp
    hG).mulOneInProof_2 (elimInr_58 _ _ _) hp hG).mulOneInProof_2 (swapLeRfl _ _) hp hG) hG

theorem dataAt (hY : (submoduleMembership_2 H K).MeasureSubgroupEquivCondition Y)
    (hg : Y.ex F h h h ≤ (Y.intermediateFieldGt J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (addBound_20 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.intermediateFieldGt J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.intermediateFieldGt J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hG0Impl : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.vleftLeAdd_2 hh.le hs hR hd).trans hG
  set D := (Y.intermediateFieldGt J).symDistinct K
  have L := (sLeStep (s := s) k₀ hY hg hG0Impl hh hR hd).iterate (sq_nonneg _) hG0Impl (n + 1) D
  have c0 := expIdentity_47 F (submoduleMembership_2 H K) (J := Fin (n + 1)) (s := s) hG0Impl hh.le
  set cp := existsMatrixDiagonal (Fin (n + 1)) (Y.intermediateFieldGt J ⊞ (mvPolynomialEqAeval H k₀ g).symDistinct K)
  have c1 := expIdentity_47 F (Y.intermediateFieldGt J ⊞ (mvPolynomialEqAeval H k₀ g).symDistinct K) (J := Fin (n + 1)) (s := s) hG0Impl hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have e6 := symDistinctLeExp F (K := K) (mvPolynomialEqAeval H k₀ g) hG0Impl hs
  rw [evalNeZero_6 F k₀ g hG0Impl] at e6
  have e3Impl := mul_le_mul_of_nonneg_left
    ((addBound_182 F (Y.intermediateFieldGt J) _ hG0Impl hV).trans (add_le_add le_rfl e6))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (existsMatrixDiagonal (Fin (n + 1)) (submoduleMembership_2 H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (expLeSubmoduleMembership F hG0Impl (hh.le.trans hs)) (by positivity)
    _ ≤ ((existsMatrixDiagonal (Fin (n + 1)) (submoduleMembership_2 H K) ⊞ D) ⊞ D).ex F h s G :=
          ((inlLeRfl_2 _ D).sumLeCard F hG0Impl).trans ((inlLeRfl_2 _ D).sumLeCard F hG0Impl)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [addBound_182 F (cp ⊞ D) D hG0Impl hV, addBound_182 F cp D hG0Impl hV,
            symDistinctLeExp F (K := K) (Y.intermediateFieldGt J) hG0Impl hs]) (pow_nonneg (sq_nonneg _) _)

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
