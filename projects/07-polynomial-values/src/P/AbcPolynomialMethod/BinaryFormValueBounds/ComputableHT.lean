module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.LinearIndependentIdentity
public import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

@[expose] public section

namespace Arithmetic
open modularFormCard

def lamIdentityBlockSize (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ := powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t))
def matrixBlockSize (B blockSizeImpl : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixInProof_63 cF d t (B (blockSizeImpl (lamIdentityBlockSize s memSupportIffCoeffSum kf d t))) ((B (blockSizeImpl (lamIdentityBlockSize s memSupportIffCoeffSum kf d t)) + 1) * blockSizeImpl (lamIdentityBlockSize s memSupportIffCoeffSum kf d t))
def constantSizeCInProof_7 (B constantSizeCImpl : ℕ → ℕ) (k : ℕ) : ℕ := (B (constantSizeCImpl k) + B (constantSizeCImpl k) + 1) * constantSizeCImpl k
def arithmeticInProof_246 (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def NumberFieldRulesConditionCondition (B : ℕ → ℕ) : Prop := ∀ T : FinDecDepRulesData, T.ArithmeticBoundConditionCondition → T.ValuationConditionConjCondition (B T.k) (B T.k)
def CardCondition_5 (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
def MvPolynomialMonicCondition (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) : Prop := ∀ l, IsDomainIsUnitCondition s l (memSupportIffCoeffSum l) (kf l)

theorem IntegerPrimeVanishingCriterion.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q) (hJImpl : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : IntegerPrimeVanishingCriterion ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6Impl
  have castNonnegDivNonneg : ∀ {f : MvPolynomial ι ℤ}, CharZeroCondition k Q₁ J f → CharZeroCondition k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (valueNonneg_15 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hJImpl).trans h1) h2 (fun i => ⟨castNonnegDivNonneg (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨castNonnegDivNonneg ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6Impl

theorem cardConditionConstantSizeC {B constantSizeCImpl : ℕ → ℕ} (mBImpl : Monotone B) (hM : NumberFieldRulesConditionCondition B) (hC : CardConstantSizeCCondition constantSizeCImpl) :
    CardCondition_5 (constantSizeCInProof_7 B constantSizeCImpl) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Impl
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Impl
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem abcStatementRelativeInequalityAt_3 {B blockSizeImpl memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : CardCondition_5 B) (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : NumberFieldLmulCharpolyCondition cF) (hA : CardPrimeCondition) (hc : MvPolynomialMonicCondition s memSupportIffCoeffSum kf) (d t : ℕ) :
    AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (matrixBlockSize B blockSizeImpl cF s memSupportIffCoeffSum kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPolynomialEqZero_2 _ _
  refine linearIndependentIdentity cF hF hA s _ _ d t _ _ hd (hc (lamIdentity s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)) hd (unfoldLe d t)
  rw [lamIdentityBlockSize]
  generalize powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) (memSupportIffCoeffSum (lamIdentity s d t)) (kf (lamIdentity s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl))

theorem computableConstantSizeC {B constantSizeCImpl : ℕ → ℕ} (cBImpl : Computable B) (mvPolynomialBound : Computable constantSizeCImpl) : Computable (constantSizeCInProof_7 B constantSizeCImpl) :=
  coeffMemW (coeffIdentity (coeffIdentity (cBImpl.comp mvPolynomialBound) (cBImpl.comp mvPolynomialBound)) (computableGtC 1)) mvPolynomialBound

theorem computableBlockSize_2 {B blockSizeImpl memSupportIffCoeffSum kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (cBImpl : Computable B) (isAdicCompleteSpan : Computable blockSizeImpl)
    (cc : Computable₂ cF) (cm : Computable memSupportIffCoeffSum) (matrixInProof_23 : Computable kf) : Computable₂ (matrixBlockSize B blockSizeImpl cF s memSupportIffCoeffSum kf) := by
  have cl := computableGtLamIdentity s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => lamIdentityBlockSize s memSupportIffCoeffSum kf a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (matrixInProof_23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSizeImpl (lamIdentityBlockSize s memSupportIffCoeffSum kf a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (blockSizeImpl (lamIdentityBlockSize s memSupportIffCoeffSum kf a.1 a.2)) := cBImpl.comp h1
  exact computableGtMatrix_2 cc Computable.fst Computable.snd h2 (coeffMemW (coeffIdentity h2 (computableGtC 1)) h1)

theorem computableInProof_25 {A : ℕ → ℕ → ℕ} (isAdicCompleteIdeal_2 : Computable₂ A) : Computable (arithmeticInProof_246 A) :=
  computableGtPow (computableGtC 3) (isAdicCompleteIdeal_2.comp (computableGtC 1) Computable.id)

end Arithmetic
