module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

@[expose] public section

noncomputable section
namespace Arithmetic
open modularFormCard

theorem FinDecDepRulesData.ValuationConditionConjCondition.mono {T : FinDecDepRulesData} {J₀ Q J₁ Q₁ : ℕ} (h : T.ValuationConditionConjCondition J₀ Q) (hJImpl : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.ValuationConditionConjCondition J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJImpl) hJ') y ⟨hy.zero, hy.adm, fun v hvImpl l => le_trans ?_ (hy.small v hvImpl l), hy.wt, hy.mvPolynomialIffValuation⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def CardConstantSizeCCondition (constantSizeCImpl : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinDecDepRulesData, (∀ T ∈ 𝒯, T.ArithmeticBoundConditionCondition ∧ T.k ≤ constantSizeCImpl k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValuationConditionConjCondition J₀ Q) → IntegerPrimeVanishingCriterion ι κ φ n s k ((J₀ + Q + 1) * constantSizeCImpl k) ((Q + 1) * constantSizeCImpl k)

def BlockSizeCardCondition (blockSizeImpl : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSizeImpl k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSizeImpl k) J₀ Q →
    NumberFieldFinrankCondition_11 d ι κ n s k J₀ ((Q + 1) * blockSizeImpl k)

def ComputableCondition_25 : Prop := ∃ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum ∧ Computable kf ∧ ∀ l, IsDomainIsUnitCondition s l (memSupportIffCoeffSum l) (kf l)

theorem existsArithmetic : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, IsDomainIsUnitCondition s l m κ :=
  ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.hNeIsHomogeneous

theorem cardLeAdd_4 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (LtImpl r) ≤ powEqMul d r s l m κ ∧ 7 ≤ powEqMul d r s l m κ ∧ d + 1 ≤ powEqMul d r s l m κ ∧ m + 1 ≤ powEqMul d r s l m κ := by
  have h1 : m + 1 ≤ submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) := by
    have : m + 1 ≤ submoduleInProof_26 m := by unfold submoduleInProof_26; nlinarith
    nlinarith [Nat.zero_le (subgroupEquiv d κ (d + 1)), Nat.zero_le (submoduleInProof_26 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (LtImpl r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [powEqMul, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6Impl : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8Impl : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9Impl : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem unfoldLe (d t : ℕ) : 2 ≤ lamIdentityMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamIdentityMatrix
  nlinarith

theorem existsConstantSizeCBlockSize {constantSizeCImpl blockSizeImpl : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : CardConstantSizeCCondition constantSizeCImpl) (hO : BlockSizeCardCondition blockSizeImpl) (hF : NumberFieldLmulCharpolyCondition cF)
    (hA : CardPrimeCondition) (hG : MaxCandidateOrderCondition) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : IsDomainIsUnitCondition s (lamIdentity s d t) m κ) :
    ∃ 𝒯 : List FinDecDepRulesData, (∀ T ∈ 𝒯, T.ArithmeticBoundConditionCondition ∧ T.k ≤ constantSizeCImpl (blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValuationConditionConjCondition J₀ Q) → AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (matrixInProof_63 cF d t
        ((J₀ + Q + 1) * constantSizeCImpl (blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ)))
        (((Q + 1) * constantSizeCImpl (blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ)) + 1) * blockSizeImpl (powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamIdentityMatrix d t) s (lamIdentity s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamIdentity s d t) m κ hd (unfoldLe d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSizeImpl k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (LtImpl (lamIdentityMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (blockSizeImpl k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans hkkImpl) (h3.trans hkkImpl)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem mvPolynomialEqZero_2 (ε A : ℝ) : AbcStatement.RelativeInequalityAt 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem abcStatementRelativeInequalityAt_2 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.RelativeInequalityAt d ε A) : AbcStatement.RelativeInequalityAt d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (abcStatementNonneg x)
  linarith

theorem existsNilCons (hM : ComputableMonotoneCondition) (𝒯 : List FinDecDepRulesData) (h : ∀ T ∈ 𝒯, T.ArithmeticBoundConditionCondition) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.ValuationConditionConjCondition J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem abcStatementUniform {constantSizeCImpl blockSizeImpl : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl) (hO : BlockSizeCardCondition blockSizeImpl)
    (hF : NumberFieldLmulCharpolyCondition cF) (hA : CardPrimeCondition) (hG : MaxCandidateOrderCondition) : AbcStatement.UniformImpl := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, mvPolynomialEqZero_2 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := existsArithmetic
  obtain ⟨m, κ, hc⟩ := hs (lamIdentity s d t)
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, abcStatementRelativeInequalityAt_2 ht.le (h J₀ Q hH)⟩

end Arithmetic
