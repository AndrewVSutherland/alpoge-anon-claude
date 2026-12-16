module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.HeightTransfer
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ExpBoundBound

@[expose] public section

noncomputable section
namespace Corollaries.LaplacianWNonnegTheory
open Finset NumberField IsDedekindDomain Height Module MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

variable {K : Type} [Field K] {k : ℕ}

private def inlElim_2 (s a : K) (t : Fin k → K) : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | .inl o => o.elim s t
  | .inr none => a
  | .inr (some (.inl j)) => t j - 1
  | .inr (some (.inr j)) => a * t j - 1

private def genusRangeIcc_2 (k : ℕ) : Fin 2 → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) := ![.inl none, .inr none]

private def mvPolynomialInProof_720 (f : MvPolynomial (Fin 2) ℤ) :
    Option (Fin k ⊕ Fin k) → MvPolynomial (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ℤ
  | none => rename (genusRangeIcc_2 k) f
  | some (.inl j) => X (.inr (some (.inl j))) - X (.inl (some j)) + 1
  | some (.inr j) => X (.inr (some (.inr j))) - X (.inr none) * X (.inl (some j)) + 1

private def valuationIdentity_5 (f : MvPolynomial (Fin 2) ℤ) (s a : K) : K :=
  -aeval ![s, a] (pderiv 0 f) / aeval ![s, a] (pderiv 1 f)

private def inlInr_118 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K) :
    Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k) → K
  | i, .inl o => if i = o then 1 else 0
  | i, .inr none => if i = none then valuationIdentity_5 f s a else 0
  | i, .inr (some (.inl j)) => if i = some j then 1 else 0
  | i, .inr (some (.inr j)) => t j * (if i = none then valuationIdentity_5 f s a else 0) + a * if i = some j then 1 else 0

private def OrthonormalCondition (I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) : Prop :=
  I none = .inl none ∧ ∀ j, I (some j) = .inl (some j) ∨ I (some j) = .inr (some (.inl j)) ∨
    I (some j) = .inr (some (.inr j))

open Classical in
private def frameInProof_43 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  | none => .inl none
  | some j =>
    if p ∈ Q ∧ 0 < valuationIdentity (p.valuation K) (t j - 1) ∧ valuationIdentity (p.valuation K) (a * t j - 1) ≤ valuationIdentity (p.valuation K) (t j - 1)
    then .inr (some (.inl j))
    else if p ∈ Q ∧ 0 < valuationIdentity (p.valuation K) (a * t j - 1) then .inr (some (.inr j)) else .inl (some j)

private theorem injectiveInProof_164 : Function.Injective (genusRangeIcc_2 k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [genusRangeIcc_2]

private theorem inlElimIdentity (s a : K) (t : Fin k → K) : inlElim_2 s a t ∘ genusRangeIcc_2 k = ![s, a] := by
  funext i
  fin_cases i <;> rfl

private theorem aevalEqInl_2 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    (l : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) :
    aeval (inlElim_2 s a t) (pderiv l (rename (genusRangeIcc_2 k) f)) =
      if l = .inl none then aeval ![s, a] (pderiv 0 f) else
        if l = .inr none then aeval ![s, a] (pderiv 1 f) else 0 := by
  by_cases h0 : l = .inl none
  · subst h0
    simp only [↓reduceIte]
    rw [show (Sum.inl none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = genusRangeIcc_2 k 0 from rfl,
      pderiv_rename injectiveInProof_164, aeval_rename, inlElimIdentity]
  by_cases h1 : l = .inr none
  · subst h1
    simp only [reduceCtorEq, ↓reduceIte]
    rw [show (Sum.inr none : Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) = genusRangeIcc_2 k 1 from rfl,
      pderiv_rename injectiveInProof_164, aeval_rename, inlElimIdentity]
  simp only [h0, h1, ↓reduceIte]
  rw [pderiv_eq_zero_of_notMem_vars, map_zero]
  intro hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hl)
  fin_cases i
  · exact h0 rfl
  · exact h1 rfl

private theorem tangentMvPolynomial {f : MvPolynomial (Fin 2) ℤ} {s a : K} {t : Fin k → K} (hf : aeval ![s, a] f = 0)
    (hf' : aeval ![s, a] (pderiv 1 f) ≠ 0) :
    TangentImpl (mvPolynomialInProof_720 f) (inlElim_2 s a t) (inlInr_118 f s a t) := by
  refine ⟨?_, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _ | _)
    · simp only [mvPolynomialInProof_720]
      rw [aeval_rename, inlElimIdentity, hf]
    all_goals simp [mvPolynomialInProof_720, inlElim_2]
  · let e := Equiv.optionEquivSumPUnit.{0} (Fin k ⊕ Fin k)
    let M := Matrix.of fun i j : Option (Fin k ⊕ Fin k) =>
      aeval (inlElim_2 s a t) (pderiv (.inr j) (mvPolynomialInProof_720 f i))
    have hM : Matrix.reindex e e M = Matrix.fromBlocks 1 (Matrix.of fun i (_ : PUnit) => M (some i) none) 0
        (Matrix.of fun _ _ => aeval ![s, a] (pderiv 1 f)) := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;>
          simp [e, M, mvPolynomialInProof_720, Matrix.one_apply, Pi.single_apply]
      · simp [e, M]
      · simp [e, M, mvPolynomialInProof_720, aevalEqInl_2]
      · simp [e, M, mvPolynomialInProof_720, aevalEqInl_2]
    change M.det ≠ 0
    rw [← Matrix.det_reindex_self e, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_unique]
    exact hf'
  · rintro i (_ | j | j)
    · simp only [mvPolynomialInProof_720, aevalEqInl_2]
      simp [Fintype.sum_sum_type, inlInr_118]
      split_ifs
      · rw [valuationIdentity_5, div_mul_cancel₀ _ hf', add_neg_cancel]
      · simp
    · simp [mvPolynomialInProof_720, inlInr_118, Fintype.sum_sum_type, Pi.single_apply]
    · simp [mvPolynomialInProof_720, inlInr_118, Fintype.sum_sum_type, Pi.single_apply]
      rcases i with _ | i
      · simp [inlElim_2, mul_comm]
      · by_cases h : j = i
        · subst h
          simp [inlElim_2]
        · simp [h, Ne.symm h]

private theorem boundedDegreeMvPolynomial_103 (sizes : MvPolynomialBoundedDegreeCondition) {g : ℕ} {f : MvPolynomial (Fin 2) ℤ} (hf : Bounded g f)
    (hg : 3 * k + 2 ≤ g) (i : Option (Fin k ⊕ Fin k)) : Bounded g (mvPolynomialInProof_720 (k := k) f i) := by
  let V := Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)
  have mono : ∀ {m n : ℕ} {P : MvPolynomial V ℤ}, m ≤ n → Bounded m P → Bounded n P :=
    fun h => (sizes V V _ _ _ 0).1 h
  have hX : ∀ l : V, Bounded 1 (X l : MvPolynomial V ℤ) := (sizes V V 0 0 0 0).2.2.1
  have honeImpl : ∀ m, Bounded m (1 : MvPolynomial V ℤ) := fun m => by
    simpa using (sizes V V m 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : ∀ {m} {P : MvPolynomial V ℤ}, Bounded m P → Bounded m (-P) := fun h => (sizes V V _ 0 _ 0).2.2.2.2.1 h
  have haddImpl : ∀ {m} {P Q : MvPolynomial V ℤ}, Bounded m P → Bounded m Q → Bounded (m + 1) (P + Q) :=
    fun h h' => (sizes V V _ 0 _ _).2.2.2.2.2.1 h h'
  have hmul : ∀ {m n} {P Q : MvPolynomial V ℤ}, Bounded m P → Bounded n Q → Bounded (m + n) (P * Q) :=
    fun h h' => (sizes V V _ _ _ _).2.2.2.2.2.2.1 h h'
  rcases i with _ | j | j
  · exact (sizes (Fin 2) V g g f f).2.2.2.2.2.2.2.2.2.1 hf _
  · have hk : 0 < k := j.pos
    simp only [mvPolynomialInProof_720, sub_eq_add_neg]
    exact mono (by omega) (haddImpl (haddImpl (hX _) (hneg (hX _))) (honeImpl 2))
  · have hk : 0 < k := j.pos
    simp only [mvPolynomialInProof_720, sub_eq_add_neg]
    exact mono (by omega) (haddImpl (haddImpl (mono (by norm_num) (hX _)) (hneg (hmul (hX _) (hX _)))) (honeImpl 3))

private theorem detEqProd_4 {R : Type} [CommRing R] (M : Matrix (Option (Fin k)) (Option (Fin k)) R)
    (h0 : ∀ i, M (some i) none = 0) (h1 : ∀ i j, i ≠ j → M (some i) (some j) = 0) :
    M.det = M none none * ∏ j, M (some j) (some j) := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv k) M, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, finSuccEquiv_zero, finSuccEquiv_succ, h0,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [← Matrix.det_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, h1 i j hij]

private theorem matrixIdentity_196 (f : MvPolynomial (Fin 2) ℤ) (s a : K) (t : Fin k → K)
    {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)} (hI : OrthonormalCondition I) :
    matrixDet_3 (inlElim_2 s a t) (inlInr_118 f s a t) I =
      s⁻¹ * ∏ j, inlInr_118 f s a t (some j) (I (some j)) / inlElim_2 s a t (I (some j)) := by
  obtain ⟨hI0, hI⟩ := hI
  rw [matrixDet_3, detEqProd_4]
  · simp [hI0, inlInr_118, inlElim_2]
  · intro i
    simp [hI0, inlInr_118]
  · intro i j hij
    have hij' : (some i : Option (Fin k)) ≠ some j := by simpa using hij
    rcases hI j with h | h | h <;> simp [h, inlInr_118, hij']

private theorem inlInrNeZero_3 (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K} (ha : a ≠ 0)
    (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) {I : Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)}
    (hI : OrthonormalCondition I) (j : Fin k) : inlInr_118 f s a t (some j) (I (some j)) / inlElim_2 s a t (I (some j)) ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := ht j
  rcases hI.2 j with h | h | h <;> simp [h, inlInr_118, inlElim_2, ha, h0, sub_ne_zero.2 h1, sub_ne_zero.2 h2]

private theorem logEqValuationIdentity [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0) :
    Real.log (w y) = -(valuationIdentity (w.maximalIdeal.valuation K) y : ℝ) * normFinrank w.maximalIdeal := by
  have hvImpl : w.maximalIdeal.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl,
    NNReal.coe_zpow, Real.log_zpow, NNReal.coe_natCast, valuationIdentity, Int.cast_neg, neg_neg, normFinrank, WithZero.toAdd_unzero_eq_log hvImpl]

private theorem infinitePlaceEqZero_8 [NumberField K] {x : K} (hx : x ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace K, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  have differentiableOnEqExp := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_prod fun v _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne',
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx] at differentiableOnEqExp
  simpa [Real.log_pow] using differentiableOnEqExp

private theorem oneIdentity_487 [NumberField K] (w : FinitePlace K) {y : K} (hy : y ≠ 0)
    (h : w.maximalIdeal.valuation K y = 1) : w y = 1 := by
  have differentiableOnEqExp := logEqValuationIdentity w hy
  rw [(valuationIdentityIff_9 _ hy).2 h] at differentiableOnEqExp
  simp only [Int.cast_zero, neg_zero, zero_mul] at differentiableOnEqExp
  exact Real.eq_one_of_pos_of_log_eq_zero (FinitePlace.pos_iff.2 hy) differentiableOnEqExp

private theorem logEqStepBound [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) (j : Fin k) :
    Real.log (w (t j * (inlInr_118 f s a t (some j) (frameInProof_43 Q a t w.maximalIdeal (some j)) /
        inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal (some j))))) =
      (stepBoundInProof_2 (w.maximalIdeal.valuation K) (t j) (a * t j) : ℝ) * normFinrank w.maximalIdeal := by
  obtain ⟨ht0Impl, ht1Impl, powIdentity_75⟩ := ht j
  have hCoeffEqAlgebraMap : t j - 1 ≠ 0 := sub_ne_zero.2 ht1Impl
  have hMulNeSubNeZero : a * t j - 1 ≠ 0 := sub_ne_zero.2 powIdentity_75
  have hMulNeMulNeZero_7 : a * t j ≠ 0 := mul_ne_zero ha ht0Impl
  simp only [frameInProof_43]
  split_ifs with h1 h2 <;> set v := w.maximalIdeal.valuation K with hvImpl <;>
    have hord1 : valuationIdentity v 1 = 0 := (valuationIdentityIff_9 v one_ne_zero).2 (map_one v)
  · have hz : t j * (inlInr_118 f s a t (some j) (.inr (some (.inl j))) /
        inlElim_2 s a t (.inr (some (.inl j)))) = t j * (t j - 1)⁻¹ := by
      simp [inlInr_118, inlElim_2]
    have hordImpl : valuationIdentity v (t j) = 0 := by
      have := (valuationIdentityIdentity_9 v one_ne_zero hCoeffEqAlgebraMap (hord1 ▸ h1.2.1)).2
      rwa [add_sub_cancel, hord1] at this
    rw [hz, logEqValuationIdentity w (mul_ne_zero ht0Impl (inv_ne_zero hCoeffEqAlgebraMap)),
      orderIdentity_2 v ht0Impl (inv_ne_zero hCoeffEqAlgebraMap), orderIdentity, hordImpl]
    have hc : stepBoundInProof_2 v (t j) (a * t j) = valuationIdentity v (t j - 1) := by
      simp only [stepBoundInProof_2, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (inlInr_118 f s a t (some j) (.inr (some (.inr j))) /
        inlElim_2 s a t (.inr (some (.inr j)))) = (a * t j) * (a * t j - 1)⁻¹ := by
      simp [inlInr_118, inlElim_2]; ring
    have hordImpl : valuationIdentity v (a * t j) = 0 := by
      have := (valuationIdentityIdentity_9 v one_ne_zero hMulNeSubNeZero (hord1 ▸ h2.2)).2
      rwa [add_sub_cancel, hord1] at this
    rw [hz, logEqValuationIdentity w (mul_ne_zero hMulNeMulNeZero_7 (inv_ne_zero hMulNeSubNeZero)),
      orderIdentity_2 v hMulNeMulNeZero_7 (inv_ne_zero hMulNeSubNeZero), orderIdentity, hordImpl]
    have hc : stepBoundInProof_2 v (t j) (a * t j) = valuationIdentity v (a * t j - 1) := by
      have := h2.2
      simp only [hw, true_and, not_and, not_le] at h1
      simp only [stepBoundInProof_2, max_def]; split_ifs <;> omega
    rw [hc]; push_cast; ring
  · have hz : t j * (inlInr_118 f s a t (some j) (.inl (some j)) / inlElim_2 s a t (.inl (some j))) = 1 := by
      simp [inlInr_118, inlElim_2, ht0Impl]
    have hc : stepBoundInProof_2 v (t j) (a * t j) = 0 := by
      simp only [hw, true_and, not_and, not_le, not_lt] at h1 h2
      simp only [stepBoundInProof_2, max_def]; split_ifs <;> omega
    rw [hz, hc, map_one, Real.log_one]; simp

open Classical in
private theorem stepBoundNeLog [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ha : a ≠ 0) (ht : ∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (w : FinitePlace K) (hw : w.maximalIdeal ∈ Q) :
    (((∑ j, stepBoundInProof_2 (w.maximalIdeal.valuation K) (t j) (a * t j)) -
      if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        stepBoundInProof_2 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) * normFinrank w.maximalIdeal ≤
      ∑ j, Real.log (w (t j * (inlInr_118 f s a t (some j) (frameInProof_43 Q a t w.maximalIdeal (some j)) /
        inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal (some j))))) -
      if ∃ i, w (inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  rw [Finset.sum_congr rfl fun j _ => logEqStepBound f ha ht Q w hw j, ← Finset.sum_mul]
  have hL : 0 ≤ normFinrank w.maximalIdeal := Real.log_natCast_nonneg _
  have hind : (if ∃ i, w (inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal i)) ≠ 1 then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ((if w.maximalIdeal.valuation K s ≠ 1 ∨ ∃ j, w.maximalIdeal.valuation K (t j) ≠ 1 ∨
        stepBoundInProof_2 (w.maximalIdeal.valuation K) (t j) (a * t j) ≠ 0 then 1 else 0 : ℤ) : ℝ) *
        normFinrank w.maximalIdeal := by
    split_ifs with hex hδ
    · simp [normFinrank]
    · exfalso
      refine hδ ?_
      obtain ⟨i, hi⟩ := hex
      rcases i with _ | j
      · exact Or.inl fun h => hi (oneIdentity_487 w hs h)
      · refine Or.inr ⟨j, ?_⟩
        simp only [frameInProof_43] at hi
        split_ifs at hi with h1 h2
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h1.2.1 (le_max_of_le_right (le_max_left _ _))))
        · exact Or.inr (ne_of_gt (lt_of_lt_of_le h2.2 (le_max_of_le_right (le_max_right _ _))))
        · exact Or.inl fun h => hi (oneIdentity_487 w (ht j).1 h)
    · simp only [Int.cast_one, one_mul]; exact hL
    · simp
  push_cast at hind ⊢
  rw [sub_mul]
  linarith

open Classical in
private theorem logEqZero_17 [NumberField K] (f : MvPolynomial (Fin 2) ℤ) {s a : K} {t : Fin k → K}
    (hs : s ≠ 0) (ht : ∀ j, t j ≠ 0) (Q : Finset (HeightOneSpectrum (𝓞 K))) (w : FinitePlace K)
    (hw : w.maximalIdeal ∉ Q) (hs1 : w.maximalIdeal.valuation K s = 1)
    (ht1Impl : ∀ j, w.maximalIdeal.valuation K (t j) = 1) :
    ∑ j, Real.log (w (t j * (inlInr_118 f s a t (some j) (frameInProof_43 Q a t w.maximalIdeal (some j)) /
        inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal (some j))))) -
      (if ∃ i, w (inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal i)) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := by
  have hI : ∀ j, frameInProof_43 Q a t w.maximalIdeal (some j) = .inl (some j) := fun j => by simp [frameInProof_43, hw]
  have hex : ¬ ∃ i, w (inlElim_2 s a t (frameInProof_43 Q a t w.maximalIdeal i)) ≠ 1 := by
    rintro ⟨i, hi⟩
    rcases i with _ | j
    · exact hi (oneIdentity_487 w hs hs1)
    · rw [hI j] at hi
      exact hi (oneIdentity_487 w (ht j) (ht1Impl j))
  simp only [hex, ↓reduceIte, sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hI j]
  simp [inlInr_118, inlElim_2, ht j]

private theorem frameInProof_89 [NumberField K] (Q : Finset (HeightOneSpectrum (𝓞 K))) (a : K) (t : Fin k → K)
    (p : HeightOneSpectrum (𝓞 K)) : OrthonormalCondition (frameInProof_43 Q a t p) := by
  refine ⟨rfl, fun j => ?_⟩
  simp only [frameInProof_43]
  split_ifs <;> simp

private theorem inlInProof_49 : OrthonormalCondition (k := k) Sum.inl := ⟨rfl, fun _ => .inl rfl⟩

theorem sizesFrames : SubmoduleConditionConeCondition := by
  intro sizes G frames g k f hg hf K _ _ hK s a t rEqZero hf1 hs ha ht
  classical
  have hcard : Fintype.card (Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega
  obtain h | h := frames g (Option (Fin k)) (Option (Fin k ⊕ Fin k)) (mvPolynomialInProof_720 f) hcard
    (boundedDegreeMvPolynomial_103 sizes hf hg) K hK (inlElim_2 s a t) (inlInr_118 f s a t) (tangentMvPolynomial rEqZero hf1)
  · exact .inl h
  right
  intro Q hQ
  set x := inlElim_2 s a t
  set v := inlInr_118 f s a t
  have htne : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have hprodImpl : ∏ j, t j ≠ 0 := prod_ne_zero_iff.2 fun j _ => htne j
  set P : K := (s * ∏ j, t j)⁻¹ with hPdef
  have hP : P ≠ 0 := inv_ne_zero (mul_ne_zero hs hprodImpl)
  set z : (Option (Fin k) → Option (Fin k) ⊕ Option (Fin k ⊕ Fin k)) → Fin k → K :=
    fun I j => t j * (v (some j) (I (some j)) / x (I (some j)))
  have hjacImpl : ∀ I, OrthonormalCondition I → matrixDet_3 x v I = P * ∏ j, z I j := by
    intro I hI
    rw [matrixIdentity_196 f s a t hI, hPdef, prod_mul_distrib]
    field_simp
    rfl
  have hz : ∀ I, OrthonormalCondition I → ∀ j, z I j ≠ 0 := fun I hI j =>
    mul_ne_zero (htne j) (inlInrNeZero_3 f ha ht hI j)
  have hMapZeroDistinct_2 : ∀ I, OrthonormalCondition I → matrixDet_3 x v I ≠ 0 := fun I hI => by
    rw [hjacImpl I hI]
    exact mul_ne_zero hP (prod_ne_zero_iff.2 fun j _ => hz I hI j)
  have key := h (fun _ => Sum.inl) (fun w => frameInProof_43 Q a t w.maximalIdeal) (fun _ => hMapZeroDistinct_2 _ inlInProof_49)
    (fun w => hMapZeroDistinct_2 _ (frameInProof_89 Q a t w.maximalIdeal))
  have hsum : ∑ l, logHeight₁ (x l) = leTransZeroLeOne_2 s a t := by
    simp only [x, Fintype.sum_sum_type, Fintype.sum_option, inlElim_2, Option.elim, leTransZeroLeOne_2, sum_add_distrib]
    ring
  rw [hsum] at key
  refine le_trans ?_ (key.trans_eq (by ring))
  have hinf : matrixDet_3 x v Sum.inl = P := by
    rw [hjacImpl _ inlInProof_49]
    refine (mul_eq_left₀ hP).2 (prod_eq_one fun j _ => ?_)
    simp only [z, v, x, inlInr_118, inlElim_2, Option.elim, ite_true]
    field_simp [htne j]
  set Y : FinitePlace K → ℝ := fun w =>
    (∑ j, Real.log (w (z (frameInProof_43 Q a t w.maximalIdeal) j))) -
      @ite ℝ (∃ i, w (x (frameInProof_43 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hY
  have hfin : ∀ w : FinitePlace K, Real.log (w (matrixDet_3 x v (frameInProof_43 Q a t w.maximalIdeal))) -
      @ite ℝ (∃ i, w (x (frameInProof_43 Q a t w.maximalIdeal i)) ≠ 1) (Classical.propDecidable _)
        (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 = Real.log (w P) + Y w := by
    intro w
    have hI := frameInProof_89 Q a t w.maximalIdeal
    rw [hjacImpl _ hI, map_mul, map_prod, Real.log_mul ((FinitePlace.pos_iff).2 hP).ne'
      (prod_ne_zero_iff.2 fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne'),
      Real.log_prod fun j _ => ((FinitePlace.pos_iff).2 (hz _ hI j)).ne', hY]
    ring
  have hSupportEqBy_36 : Function.support Y ⊆ (Q.image FinitePlace.mk : Set (FinitePlace K)) := by
    intro w hw
    by_contra hn
    have hSubalgebraEqLog : w.maximalIdeal ∉ Q := fun hm => hn (by
      rw [coe_image]; exact ⟨_, hm, FinitePlace.mk_maximalIdeal w⟩)
    obtain ⟨hs1, ht1Impl⟩ := hQ _ hSubalgebraEqLog
    exact hw ((congrArg₂ _ rfl (by split_ifs <;> rfl)).trans (logEqZero_17 f hs htne Q w hSubalgebraEqLog hs1 ht1Impl))
  have hSupportEqBy_31 : (Function.support fun w : FinitePlace K => Real.log (w P)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hP).subset fun w hw => ?_
    intro h1
    exact hw (by simp only [h1, Real.log_one])
  unfold Arithmetic.V.infinitePlaceMult
  beta_reduce
  rw [hinf, finsum_congr hfin, finsum_add_distrib hSupportEqBy_31 ((Q.image FinitePlace.mk).finite_toSet.subset hSupportEqBy_36),
    ← add_assoc, infinitePlaceEqZero_8 hP, zero_add, finsum_eq_sum_of_support_subset Y hSupportEqBy_36,
    sum_image fun p _ q _ h => FinitePlace.mk_eq_iff.1 h]
  refine sum_le_sum fun p hp => ?_
  have := stepBoundNeLog f hs ha ht Q (FinitePlace.mk p) (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [FinitePlace.maximalIdeal_mk] at this
  refine this.trans_eq ?_
  simp only [hY, FinitePlace.maximalIdeal_mk]
  exact congrArg₂ _ rfl (by split_ifs <;> rfl)

end Corollaries.LaplacianWNonnegTheory
