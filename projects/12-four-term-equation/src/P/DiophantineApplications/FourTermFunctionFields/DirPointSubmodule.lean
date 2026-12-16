import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace dirPointSubmodule

theorem xLtY {a b : Γ} (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold logLeNatAbs at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem aEqB_128 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b) (h2 : primrecSucc a = primrecSucc b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs at h1
  unfold primrecSucc at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem primrecSuccEqZero_63 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) : primrecSucc (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | primrecSucc (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem addIdentity_360 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : logLeNatAbs (S.finsuppStrictBound e) < logLeNatAbs (S.finsuppStrictBound g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply xLtY ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem finCasesEquivEq_5 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat (sumIdentityUnfoldEq w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h3, Equiv.swap_apply_def]

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold primrecSucc
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem withZeroNeZeroIffExistsLt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : primrecSucc a = primrecSucc b) (h : a < b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs
  unfold primrecSucc at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem valueNeg_2 {a : Γ} (ha : a ≠ 0) (ho : primrecSucc a = 0) (h : a < 1) : logLeNatAbs a < 0 := by
  have h' := withZeroNeZeroIffExistsLt ha one_ne_zero (by rw [ho, normRightCongrRight]) h
  rwa [valueEqZero_15] at h'

theorem existsExistsMemEqSupUniv_13 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ MatrixAlgCondition u S) :
    ∃ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u ∧ ∀ d, maxCoordinateValuation (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  have hi' : S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.finsuppStrictBound (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
  · simp only [MatrixAlgCondition, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have hq1Impl : S.finsuppStrictBound q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
      rw [← hq1Impl]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, hq1Impl]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply aEqB_128 _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, normRightCongrRight]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, valueEqZero_15] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have hDLtQ : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply xLtY (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, valueEqZero_15]
        have h0 := withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hc
        rw [Valuation.map_sub_swap]
        rwa [valueEqZero_15] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, hDLtQ, one_mul]
  · have hlt : S.finsuppStrictBound (u j) < S.finsuppStrictBound (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply xLtY ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt

theorem primrecSuccBound {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b) (h : a ≤ b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs at h1
  unfold primrecSucc
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem valuationNeZeroIffEq_9 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.finsuppStrictBound G) (d : S.Dir) : S.w d G = S.finsuppStrictBound G := by
  have hNeInProof : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.finsuppStrictBound G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d G) := fun d => by
    have := primrecSuccBound (hNeInProof d) h0 (S.size d G) (h d)
    rwa [S.hPrimrecSuccEqZero] at this
  exact aEqB_128 (hNeInProof d) h0 (S.size d G) (by rw [primrecSuccEqZero_63 S G subgroupZMod_3 d, S.hPrimrecSuccEqZero])

theorem unfoldSupLeLe_3 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : maxCoordinateValuation w a ≤ maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem leAntisymmEq_10 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ ∘ τ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · exact unfoldSupLeLe_3 w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact unfoldSupLeLe_3 w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem memConsNotMemNilEq {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, existsFrameFlat u]) :
    maxCoordinateValuation w (sumIdentityUnfoldEq w b) = maxCoordinateValuation w u := by
  have hs : maxCoordinateValuation w (sumIdentityUnfoldEq w b) = maxCoordinateValuation w b := leAntisymmEq_10 w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply unfoldSupLeLe_3
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply unfoldSupLeLe_3
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem valuationNeZeroIffEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ MatrixAlgCondition u S) {i j : Fin 4}
    (hi : S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hj : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.finsuppStrictBound (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [MatrixAlgCondition, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have hq1Impl : S.finsuppStrictBound q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
    rw [← hq1Impl]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hq1Impl]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply aEqB_128 _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, normRightCongrRight]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, valueEqZero_15] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have hDLtQ : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply xLtY (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, valueEqZero_15]
      have h0 := withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hc
      rw [Valuation.map_sub_swap]
      rwa [valueEqZero_15] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, hDLtQ, one_mul]

theorem valuationNeZeroIffLt_7 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y := by
  apply xLtY ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h

theorem valuationMapAddOfDistinctValEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra hNeInProof
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact hNeInProof ⟨heq.trans h, h⟩
    · exact hNeInProof ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem equivIdentity_36 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) :
    sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b ∨ (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) = S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) ∧
      S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) ∧
      sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [existsFrameFlat, hu.ne]
  have h01Impl : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have h3Impl : S.finsuppStrictBound (b 3) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (b 2) = maxCoordinateValuation S.finsuppStrictBound u := by
    unfold sumIdentityUnfoldEq at h3
    by_cases h1 : S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0) <;> by_cases h2 : S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at h3Impl ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := valuationMapAddOfDistinctValEq S.finsuppStrictBound
        (by rw [hsum, Valuation.map_neg]; exact h01Impl) h3Impl
      exact ⟨h2.trans h3.symm, (valuationNeZeroIffEq_3 S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at h3Impl ⊢
      have hPowEqPowBound_14 : S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := h3Impl
      obtain ⟨h0, h1⟩ := valuationMapAddOfDistinctValEq S.finsuppStrictBound h01Impl hPowEqPowBound_14
      exact ⟨h0.trans h1.symm, (valuationNeZeroIffEq_3 S u hu.ne hM h0 h1 d).symm⟩
  have hc2Impl : ¬ S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) := by rw [key.1]; exact lt_irrefl _
  have hd2Impl : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0)
  · left
    unfold sumIdentityUnfoldEq
    simp only [hA, valuationNeZeroIffLt_7 S d (hnb 1) (hnb 0) hA, hc2Impl, hd2Impl, ↓reduceIte]
  · by_cases hB : S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 1)
    · left
      unfold sumIdentityUnfoldEq
      simp only [hA, lt_asymm (valuationNeZeroIffLt_7 S d (hnb 0) (hnb 1) hB), hc2Impl, hd2Impl, ↓reduceIte]
    · have valuationInProof_93 : S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases hdA : S.w d (b 1) < S.w d (b 0)
      · right
        unfold sumIdentityUnfoldEq
        simp only [hA, hdA, hc2Impl, hd2Impl, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact valuationInProof_93
      · left
        unfold sumIdentityUnfoldEq
        simp only [hA, hdA, hc2Impl, hd2Impl, ↓reduceIte]

theorem powIdentity_1167 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) (x Y ContainsSpecialLinearPtsCondition : F) (hx : x ≠ 0) (hY0Impl : ContainsSpecialLinearPtsCondition ≠ 0)
    (h : logLeNatAbs (S.finsuppStrictBound (Y - ContainsSpecialLinearPtsCondition)) < logLeNatAbs (S.finsuppStrictBound ContainsSpecialLinearPtsCondition)) : S.w d (x * Y ^ 4) = S.w d (x * ContainsSpecialLinearPtsCondition ^ 4) := by
  by_cases h0 : Y - ContainsSpecialLinearPtsCondition = 0
  · rw [sub_eq_zero.1 h0]
  have hValuationDistinct_31 : S.finsuppStrictBound ContainsSpecialLinearPtsCondition ≠ 0 := (Valuation.ne_zero_iff _).2 hY0Impl
  have hlt : S.finsuppStrictBound (Y - ContainsSpecialLinearPtsCondition) < S.finsuppStrictBound ContainsSpecialLinearPtsCondition := xLtY hValuationDistinct_31 h
  have hY : S.finsuppStrictBound Y = S.finsuppStrictBound ContainsSpecialLinearPtsCondition := Valuation.map_eq_of_sub_lt _ hlt
  have hleInProof : S.finsuppStrictBound (Y ^ 3 + Y ^ 2 * ContainsSpecialLinearPtsCondition + Y * ContainsSpecialLinearPtsCondition ^ 2 + ContainsSpecialLinearPtsCondition ^ 3) ≤ S.finsuppStrictBound ContainsSpecialLinearPtsCondition ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * ContainsSpecialLinearPtsCondition ^ 4 + x * ((Y - ContainsSpecialLinearPtsCondition) * (Y ^ 3 + Y ^ 2 * ContainsSpecialLinearPtsCondition + Y * ContainsSpecialLinearPtsCondition ^ 2 + ContainsSpecialLinearPtsCondition ^ 3)) := by
    ring
  rw [he]
  have hg : x * ContainsSpecialLinearPtsCondition ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 hY0Impl)
  by_cases he0 : x * ((Y - ContainsSpecialLinearPtsCondition) * (Y ^ 3 + Y ^ 2 * ContainsSpecialLinearPtsCondition + Y * ContainsSpecialLinearPtsCondition ^ 2 + ContainsSpecialLinearPtsCondition ^ 3)) = 0
  · rw [he0, add_zero]
  apply addIdentity_360 S d hg
  apply withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.finsuppStrictBound x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.finsuppStrictBound (Y - ContainsSpecialLinearPtsCondition) * S.finsuppStrictBound (Y ^ 3 + Y ^ 2 * ContainsSpecialLinearPtsCondition + Y * ContainsSpecialLinearPtsCondition ^ 2 + ContainsSpecialLinearPtsCondition ^ 3)
        ≤ S.finsuppStrictBound (Y - ContainsSpecialLinearPtsCondition) * S.finsuppStrictBound ContainsSpecialLinearPtsCondition ^ 3 := by gcongr
    _ < S.finsuppStrictBound ContainsSpecialLinearPtsCondition * S.finsuppStrictBound ContainsSpecialLinearPtsCondition ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 hValuationDistinct_31) 3)
    _ = S.finsuppStrictBound ContainsSpecialLinearPtsCondition ^ 4 := (pow_succ' _ 3).symm


theorem mulEqAdd_78 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem invNeZeroMulInvCancelEq_2 {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  have h := mulEqAdd_78 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valueEqZero_15] at h
  linarith

theorem subIdentity_206 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, mulEqAdd_78 ha (inv_ne_zero hb), invNeZeroMulInvCancelEq_2 hb]
  ring

theorem powEqMul_73 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_78 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem primrecSuccEqZero_29 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold primrecSucc at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem primrecSuccEqZero_85 {a : Γ} (ha : primrecSucc a = 0) : primrecSucc a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold primrecSucc at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem primrecSuccEqZero_103 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact primrecSuccEqZero_29 ha (primrecSuccEqZero_85 hb)

theorem primrecSuccEqZero_75 {a : Γ} (ha : primrecSucc a = 0) (n : ℕ) : primrecSucc (a ^ n) = 0 := by
  induction n with
  | zero => simpa using normRightCongrRight
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_29 ih ha

theorem iffEqOrLtOfLeLeOfLt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hPrimrecSuccEqZero_4 : primrecSucc a = 0) (hobImpl : primrecSucc b = 0) :
    a ≤ b ↔ logLeNatAbs a ≤ logLeNatAbs b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (withZeroNeZeroIffExistsLt ha hb (hPrimrecSuccEqZero_4.trans hobImpl.symm) h)
  · intro h
    by_contra h'
    have := withZeroNeZeroIffExistsLt hb ha (hobImpl.trans hPrimrecSuccEqZero_4.symm) (not_le.1 h')
    linarith

theorem iffNotLe_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hPrimrecSuccEqZero_4 : primrecSucc a = 0) (hobImpl : primrecSucc b = 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b := by
  rw [← not_le, ← not_le, iffEqOrLtOfLeLeOfLt hb ha hobImpl hPrimrecSuccEqZero_4]

theorem pointSubmoduleEqLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (naturalInProof_38 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    pointSubmodule_2 D naturalInProof_38 a c - pointSubmodule_2 D δ0 a c =
      (naturalInProof_38 (tA D a) - δ0 (tA D a) - φ * D (tA D a)) -
      (naturalInProof_38 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (tA D a) / lam D a) +
      c * tA D a * ((naturalInProof_38 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (naturalInProof_38 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * tA D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = tA D a * lam D a * (a 0 / a 1) := by
    unfold tA; rw [div_mul_cancel₀ _ hl]; unfold subringIdentity; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam subringIdentity; field_simp
  unfold pointSubmodule_2 mvPolynomialInProof_56 jjImpl symbol
  rw [hT, hL]
  generalize D (tA D a) = X at *
  generalize tA D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem pointSubmoduleLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (naturalInProof_38 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (naturalInProof_38 g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (tA D a) ≤ 1) :
    w (pointSubmodule_2 D naturalInProof_38 a c - pointSubmodule_2 D δ0 a c) ≤ w 2 * max (w (tA D a)) (w (D (tA D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : tA D a = 0 := by unfold tA; rw [hl, div_zero]
    have hd : pointSubmodule_2 D naturalInProof_38 a c - pointSubmodule_2 D δ0 a c = naturalInProof_38 0 - δ0 0 - φ * D 0 := by
      unfold pointSubmodule_2; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [pointSubmoduleEqLam D naturalInProof_38 δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((naturalInProof_38 g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (naturalInProof_38 g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have idealSpan_49 := hE _ (div_ne_zero h1 h3)
  have naturalInProof_39 := hE _ (div_ne_zero h0 h1)
  set M := max (w (tA D a)) (w (D (tA D a) / lam D a)) with hM
  have symplecticGroupInProof_18 : w (tA D a) ≤ M := le_max_left _ _
  have hQdisj : w (D (tA D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl symplecticGroupInProof_18)
    · rw [map_mul]; exact mul_le_mul' idealSpan_49 hQdisj
  · have hinImpl : w ((naturalInProof_38 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (naturalInProof_38 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * tA D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ naturalInProof_39
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' idealSpan_49 ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (tA D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc symplecticGroupInProof_18) hinImpl
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem unfoldEquivLe_5 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sumIdentityUnfoldEq w b 0) ≤ w (sumIdentityUnfoldEq w b 1) := by
  unfold sumIdentityUnfoldEq
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem addIdentity_1089 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sumIdentityUnfoldEq w b 2 + sumIdentityUnfoldEq w b 3 = b 2 + b 3 := by
  unfold sumIdentityUnfoldEq
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem pointSubmoduleStrictBound_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b))
    (ht : S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (hNeInProof : pointSubmodule_2 D (S.δ d)
        (sumIdentityUnfoldEq S.finsuppStrictBound b) c ≠ pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) c) :
    logLeNatAbs (S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) c - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) c)) <
      logLeNatAbs (S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
               (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu.ne]
  have hbs : S.finsuppStrictBound (b 2 + b 3) = S.finsuppStrictBound (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [existsFrameFlat]
  have hLtIrreflStrictBound := addIdentity_1089 S.finsuppStrictBound b
  have h01Impl := unfoldEquivLe_5 S.finsuppStrictBound b
  have hNoetherian : maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) = S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) := (memConsNotMemNilEq S.finsuppStrictBound u b hb).trans h3.symm
  obtain ⟨-, hsmImpl, expInProof_149, hH2⟩ := hN.2.2.2.2.2.1
  have argumentInProof_16 : SubDegLowFlagData D S.finsuppStrictBound S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact expInProof_149
    · rw [List.mem_singleton.1 h, finCasesEquivEq_5]; exact hH2
  have logInProof_161 : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ maxInProof D S.finsuppStrictBound S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have locInProof_66 : finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) ≤ S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact hZImpl.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by have := S.small; simpa using this
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have hAlgebraMapBound_11 := hN.2.2.2.1
  have hIsNonarchimedeanBound := hN.2.2.2.2.1
  set a := sumIdentityUnfoldEq S.finsuppStrictBound b with mvPowerSeriesSlice
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := argumentInProof_16 hNoetherian.symm
  have h13 : S.finsuppStrictBound (a 1) ≤ S.finsuppStrictBound (a 3) := by
    rw [← hNoetherian]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 1)
  have hPowEqPowLePowRight_36 : S.finsuppStrictBound (a 2) = S.finsuppStrictBound (a 3) := by
    have hs : S.finsuppStrictBound (a 2 + a 3) < S.finsuppStrictBound (a 3) := by rw [hLtIrreflStrictBound, hbs, h3]; exact hsmImpl
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have hSwapApplyDef_4 : S.finsuppStrictBound (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ hw2Impl
  have hSwapApplyDef_16 : S.finsuppStrictBound (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, hSwapApplyDef_4, mul_one]; exact hw2Impl
  have algebraMapInProof_149 : S.finsuppStrictBound c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, hSwapApplyDef_16, div_one]
  have he : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := hφ
  have hB := pointSubmoduleLeMax_3 D S.finsuppStrictBound (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) ofMulPow_2 he algebraMapInProof_149 ht
  set c' : F := if S.finsuppStrictBound (a 0) < S.finsuppStrictBound (a 1) then 1 / 7 else 1 with hc'
  have hByIdentity_20 : S.finsuppStrictBound c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, hSwapApplyDef_16, div_one]
    · rw [map_one]
  have hQ : S.finsuppStrictBound (D (tA D a) / lam D a) ≤ max (S.finsuppStrictBound (adjoinEqA D a c')) (S.finsuppStrictBound (tA D a)) := by
    have hq : D (tA D a) / lam D a = adjoinEqA D a c' - tA D a - c' * tA D a ^ 2 := by unfold adjoinEqA; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.finsuppStrictBound c' * (S.finsuppStrictBound (tA D a) * S.finsuppStrictBound (tA D a)) ≤ 1 * (S.finsuppStrictBound (tA D a) * 1) :=
          mul_le_mul' hByIdentity_20 (mul_le_mul' le_rfl ht)
      _ = S.finsuppStrictBound (tA D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.finsuppStrictBound (a 0) < S.finsuppStrictBound (a 1) then 1 / 7 else 0 with hc0
  have hPowBound_147 : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤
      S.finsuppStrictBound (a 0) * S.finsuppStrictBound (a 1) * S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a c0) ^ 4 / S.finsuppStrictBound (a 3) ^ 2 := by
    have := logInProof_161; unfold maxInProof at this; rw [hNoetherian, map_mul, map_mul, map_pow] at this; exact this
  have hValuationDistinct_49 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 ofMulPow_2
  have hwa : ∀ i, S.finsuppStrictBound (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have hPointSubmoduleDistinct : pointSubmodule_2 D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at hPowBound_147
    exact mul_ne_zero (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ) (le_antisymm hPowBound_147 zero_le)
  have hwy : S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 hPointSubmoduleDistinct
  have hGerm := (iffEqOrLtOfLeLeOfLt (by simp [hValuationDistinct_49, hθ]) (by simp [hwa, hwy])
    (primrecSuccEqZero_29 (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _) (primrecSuccEqZero_75 hAlgebraMapBound_11 _))
    (primrecSuccEqZero_103 (primrecSuccEqZero_29 (primrecSuccEqZero_29 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _))
      (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _)) (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _))).1 hPowBound_147
  rw [mulEqAdd_78 (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ), powEqMul_73 hValuationDistinct_49,
    powEqMul_73 hθ, subIdentity_206 (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    mulEqAdd_78 (by simp [hwa]) (pow_ne_zero _ hwy), mulEqAdd_78 (hwa 0) (hwa 1),
    powEqMul_73 hwy, powEqMul_73 (hwa 3)] at hGerm
  have ht2Impl : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := (iffNotLe_3 hValuationDistinct_49 one_ne_zero (S.hPrimrecSuccEqZero _) normRightCongrRight).1 hw2Impl
    rwa [valueEqZero_15] at this
  have hValueNeZero_35 : logLeNatAbs Θ < 0 := valueNeg_2 hθ hAlgebraMapBound_11 hIsNonarchimedeanBound
  have hCoeffEqHu_3 : logLeNatAbs (S.finsuppStrictBound (a 0)) ≤ logLeNatAbs (S.finsuppStrictBound (a 1)) :=
    (iffEqOrLtOfLeLeOfLt (hwa 0) (hwa 1) (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)).1 h01Impl
  have hPowEqAddMem_3 : logLeNatAbs (S.finsuppStrictBound (a 1)) ≤ logLeNatAbs (S.finsuppStrictBound (a 3)) :=
    (iffEqOrLtOfLeLeOfLt (hwa 1) (hwa 3) (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)).1 h13
  have hK2 : S.finsuppStrictBound 2 * S.finsuppStrictBound (adjoinEqA D a c') < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a c0) := by
    by_cases hz0Impl : adjoinEqA D a c' = 0
    · rw [hz0Impl, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.finsuppStrictBound (adjoinEqA D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 hz0Impl
    have hZ' : S.finsuppStrictBound (a 0) * S.finsuppStrictBound (a 1) * S.finsuppStrictBound (a 3) * S.finsuppStrictBound (adjoinEqA D a c') ^ 4 / S.finsuppStrictBound (a 3) ^ 3 ≤
        S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 := by
      have := locInProof_66; unfold finCasesExacts at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hPowEqPowLePowRight_36] at this
      exact this
    have hCenterEqTop := (iffEqOrLtOfLeLeOfLt (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ))
      (primrecSuccEqZero_103 (primrecSuccEqZero_29 (primrecSuccEqZero_29 (primrecSuccEqZero_29 (S.hPrimrecSuccEqZero _)
        (S.hPrimrecSuccEqZero _)) (S.hPrimrecSuccEqZero _)) (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _)) (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _))
      (primrecSuccEqZero_29 (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _)
        (primrecSuccEqZero_75 hAlgebraMapBound_11 _))).1 hZ'
    rw [subIdentity_206 (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      mulEqAdd_78 (by simp [hwa]) (pow_ne_zero _ hwz),
      mulEqAdd_78 (by simp [hwa]) (hwa 3), mulEqAdd_78 (hwa 0) (hwa 1),
      powEqMul_73 hwz, powEqMul_73 (hwa 3),
      mulEqAdd_78 (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ),
      powEqMul_73 hValuationDistinct_49, powEqMul_73 hθ] at hCenterEqTop
    rw [iffNotLe_3 (mul_ne_zero hValuationDistinct_49 hwz) hwy (primrecSuccEqZero_29 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _))
      (S.hPrimrecSuccEqZero _), mulEqAdd_78 hValuationDistinct_49 hwz]
    push_cast at hGerm hCenterEqTop
    nlinarith
  have hK1 : S.finsuppStrictBound 2 * S.finsuppStrictBound (tA D a) < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a c0) := by
    by_cases ht0Impl : tA D a = 0
    · rw [ht0Impl, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.finsuppStrictBound (tA D a) ≠ 0 := (Valuation.ne_zero_iff _).2 ht0Impl
    have hT0Impl : logLeNatAbs (S.finsuppStrictBound (tA D a)) ≤ 0 := by
      have := (iffEqOrLtOfLeLeOfLt hwt one_ne_zero (S.hPrimrecSuccEqZero _) normRightCongrRight).1 ht
      rwa [valueEqZero_15] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : logLeNatAbs (S.finsuppStrictBound (a 0) / S.finsuppStrictBound (a 1) * S.finsuppStrictBound (tA D a) ^ 7) =
        logLeNatAbs (S.finsuppStrictBound (a 0)) - logLeNatAbs (S.finsuppStrictBound (a 1)) + 7 * logLeNatAbs (S.finsuppStrictBound (tA D a)) := by
      rw [mulEqAdd_78 (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        subIdentity_206 (hwa 0) (hwa 1), powEqMul_73 hwt]
      push_cast; ring
    have hFinrankEqBy_5 : primrecSucc (S.finsuppStrictBound (a 0) / S.finsuppStrictBound (a 1) * S.finsuppStrictBound (tA D a) ^ 7) = 0 :=
      primrecSuccEqZero_29 (primrecSuccEqZero_103 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _)
    have hltImpl : S.finsuppStrictBound (a 0) / S.finsuppStrictBound (a 1) * S.finsuppStrictBound (tA D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have hcaseImpl : logLeNatAbs (S.finsuppStrictBound (a 0)) - logLeNatAbs (S.finsuppStrictBound (a 1)) + 7 * logLeNatAbs (S.finsuppStrictBound (tA D a)) ≤
        7 * logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs Θ - 3 * (logLeNatAbs (S.finsuppStrictBound (a 1)) - logLeNatAbs (S.finsuppStrictBound (a 3))) ∨
        logLeNatAbs (S.finsuppStrictBound (a 0)) - logLeNatAbs (S.finsuppStrictBound (a 1)) + 7 * logLeNatAbs (S.finsuppStrictBound (tA D a)) ≤ 7 * logLeNatAbs Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.finsuppStrictBound (a 1) / S.finsuppStrictBound (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 / (S.finsuppStrictBound (a 1) / S.finsuppStrictBound (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (iffEqOrLtOfLeLeOfLt hltImpl hr hFinrankEqBy_5 (primrecSuccEqZero_103 (primrecSuccEqZero_29
          (primrecSuccEqZero_75 (S.hPrimrecSuccEqZero _) _) (primrecSuccEqZero_75 hAlgebraMapBound_11 _))
          (primrecSuccEqZero_75 (primrecSuccEqZero_103 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) _))).1 h
        rw [hL, subIdentity_206 (mul_ne_zero (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), mulEqAdd_78 (pow_ne_zero _ hValuationDistinct_49) (pow_ne_zero _ hθ),
          powEqMul_73 hValuationDistinct_49, powEqMul_73 hθ, powEqMul_73 hx,
          subIdentity_206 (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (iffEqOrLtOfLeLeOfLt hltImpl (pow_ne_zero _ hθ) hFinrankEqBy_5 (primrecSuccEqZero_75 hAlgebraMapBound_11 _)).1 h
        rw [hL, powEqMul_73 hθ] at hg
        push_cast at hg
        linarith
    rw [iffNotLe_3 (mul_ne_zero hValuationDistinct_49 hwt) hwy (primrecSuccEqZero_29 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _))
      (S.hPrimrecSuccEqZero _), mulEqAdd_78 hValuationDistinct_49 hwt]
    push_cast at hGerm
    rcases hcaseImpl with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.finsuppStrictBound (adjoinEqA D a c')) (S.finsuppStrictBound (tA D a)) →
      S.finsuppStrictBound 2 * x < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hNeInProof)) hwy
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hdiff

theorem valueNeZero_363 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [existsFrameFlat, hu.ne]

theorem pointSubmoduleIdentity_22 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b))
    (hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b)
        (hc : (S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b
        1)))
    (ht : S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≤ 1) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, sumIdentityUnfoldEq S.finsuppStrictBound b j ≠ 0 := fun j => by unfold sumIdentityUnfoldEq; exact valueNeZero_363 hu hb _
  rw [hs]
  have hif : (if S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0) =
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases hne0 : pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0) =
      pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0)
  · rw [hne0]
  have hD := pointSubmoduleStrictBound_2 hu S hN hZImpl hY hM hb hmax d h3 hz ht _ hc' hne0
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hY0Impl : pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold maxMatrix maxInProof at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 ofMulPow_2)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact powIdentity_1167 S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) hY0Impl hD

theorem mulEqAdd_110 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem powEqMul_104 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_110 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem subIdentity_198 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := mulEqAdd_110 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem absurdNotLeLe_4 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  by_contra h'
  exact absurd h (not_le.2 (xLtY ha (not_le.1 h')))

theorem valueNeZero_374 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, existsFrameFlat u]) (i : Fin 4) : sumIdentityUnfoldEq w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu]
  unfold sumIdentityUnfoldEq
  simp only [Function.comp_apply]
  exact hb' _

theorem unfoldEquivLe_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sumIdentityUnfoldEq w b 0) ≤ w (sumIdentityUnfoldEq w b 1) := by
  unfold sumIdentityUnfoldEq
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem oneIdentity_359 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have h6Impl : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w h6Impl


theorem pointSubmoduleIdentity_19 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b))
    (hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b)
        (hc : ¬ (S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound
        b 1))) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  have hNeInProof : ∀ i, sumIdentityUnfoldEq S.finsuppStrictBound b i ≠ 0 := valueNeZero_374 S.finsuppStrictBound hu.ne hb
  have hvImpl : ∀ i, S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNeInProof i)
  have hle0 := unfoldEquivLe_2 S.finsuppStrictBound b
  have valuationInProof_93 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) = S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne hle0 h
    have hByIdentity_116 : S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by
      apply xLtY ((Valuation.ne_zero_iff _).2 (hNeInProof 1))
      rw [S.size, S.size]
      exact withZeroNeZeroIffExistsLt (hvImpl 0) (hvImpl 1) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt
    exact hc ⟨fun _ => hlt, fun _ => hByIdentity_116⟩
  have hn0Impl : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by rw [valuationInProof_93]; exact lt_irrefl _
  have hByIdentity_116 : S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' hn0Impl⟩
  rw [hs, ite_eq_left hByIdentity_116, ite_eq_right hn0Impl]
  have hnA : maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := memConsNotMemNilEq S.finsuppStrictBound u b hb
  have hOneIdentity_14 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) := by rw [hnA]; exact h3
  have argumentInProof_16 : SubDegLowFlagData D S.finsuppStrictBound S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) Θ := by
    have hOne := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hOne.2.2.1
    · rw [List.mem_singleton.1 h, finCasesEquivEq_5]; exact hOne.2.2.2
  obtain ⟨hc1, -, hc3, hc4Impl, -⟩ := argumentInProof_16 hOneIdentity_14
  have hytImpl : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤
      S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0 ^ 4) /
        maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold maxMatrix maxInProof at h
    rwa [ite_eq_right hn0Impl] at h
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have h := S.small
    simpa using h
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 ofMulPow_2
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.finsuppStrictBound 7 = 1 := oneIdentity_359 S.finsuppStrictBound h2
  have hY0Impl : pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0 ≠ 0 := by
    intro h0
    have h0Impl : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0 ^ 4) /
        maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [h0Impl] at hytImpl
    exact mul_ne_zero (pow_ne_zero _ memComplSingletonIff) (pow_ne_zero _ hΘ) (le_antisymm hytImpl zero_le)
  have hPointSubmoduleNeValuation : S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 hY0Impl
  have hr1 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0 / sumIdentityUnfoldEq S.finsuppStrictBound b 1) = 1 := by rw [map_div₀, valuationInProof_93, div_self (hvImpl 1)]
  have hx0 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1 / sumIdentityUnfoldEq S.finsuppStrictBound b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hByIdentity_739 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h := withZeroNeZeroIffExistsLt memComplSingletonIff one_ne_zero (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) h2
    rwa [valueEqZero_15] at h
  have hValueNegIdentity : logLeNatAbs Θ < 0 := valueNeg_2 hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have hSwapApplyDef_8 : logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1 / sumIdentityUnfoldEq S.finsuppStrictBound b 3)) := absurdNotLeLe_4 hΘ hc1
  have Lx : logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1 / sumIdentityUnfoldEq S.finsuppStrictBound b 3)) =
      logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1)) - logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3)) := by
    rw [map_div₀, subIdentity_198 (hvImpl 1) (hvImpl 3)]
  have LieCastCondition_2 : logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1)) ≤ logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3)) := by
    apply absurdNotLeLe_4 (hvImpl 1)
    rw [hOneIdentity_14]
    exact Finset.le_sup (f := fun i => S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b i)) (Finset.mem_univ 1)
  have hSwapApplyDef_19 : logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0)) = logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1)) := by rw [valuationInProof_93]
  have submoduleInProof_19 : 4 * logLeNatAbs (S.finsuppStrictBound 2) + 2 * logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0)) + logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1)) +
      4 * logLeNatAbs (S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0)) - 2 * logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3)) := by
    rw [← hOneIdentity_14, map_mul, map_mul, map_pow] at hytImpl
    have L := absurdNotLeLe_4 (mul_ne_zero (pow_ne_zero 4 memComplSingletonIff) (pow_ne_zero 2 hΘ)) hytImpl
    rw [mulEqAdd_110 (pow_ne_zero 4 memComplSingletonIff) (pow_ne_zero 2 hΘ), powEqMul_104 memComplSingletonIff,
      powEqMul_104 hΘ, subIdentity_198 (mul_ne_zero (mul_ne_zero (hvImpl 0) (hvImpl 1))
      (pow_ne_zero 4 hPointSubmoduleNeValuation)) (pow_ne_zero 2 (hvImpl 3)), mulEqAdd_110 (mul_ne_zero (hvImpl 0) (hvImpl 1))
      (pow_ne_zero 4 hPointSubmoduleNeValuation), mulEqAdd_110 (hvImpl 0) (hvImpl 1), powEqMul_104 hPointSubmoduleNeValuation,
      powEqMul_104 (hvImpl 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at hc4Impl
  have Lt : tA D (sumIdentityUnfoldEq S.finsuppStrictBound b) ≠ 0 →
      2 * logLeNatAbs (S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b))) + logLeNatAbs (S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1 / sumIdentityUnfoldEq S.finsuppStrictBound b 3)) < logLeNatAbs Θ ∧
      logLeNatAbs (S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b))) < 0 := by
    intro hT
    have hT' : S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := absurdNotLeLe_4 (pow_ne_zero 7 hT') h
      rw [powEqMul_104 hT', subIdentity_198 (mul_ne_zero (pow_ne_zero _ memComplSingletonIff)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), mulEqAdd_110 (pow_ne_zero _ memComplSingletonIff)
        (pow_ne_zero _ hΘ), powEqMul_104 memComplSingletonIff, powEqMul_104 hΘ,
        powEqMul_104 hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := absurdNotLeLe_4 (pow_ne_zero 7 hT') h
      rw [powEqMul_104 hT', powEqMul_104 hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≤ 1 := by
    by_cases hT : tA D (sumIdentityUnfoldEq S.finsuppStrictBound b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply xLtY one_ne_zero
    rw [valueEqZero_15]
    exact (Lt hT).2
  have hX2 : S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) <
      S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) := by
    have he : pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0 =
        2 / 7 * (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b) * mvPolynomialInProof_56 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)) := by
      unfold pointSubmodule_2; ring
    rw [he]
    by_cases hT : tA D (sumIdentityUnfoldEq S.finsuppStrictBound b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 hPointSubmoduleNeValuation
    by_cases hJImpl : mvPolynomialInProof_56 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) = 0
    · rw [hJImpl, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 hPointSubmoduleNeValuation
    have hT' : S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hJImpl
    have naturalInProof_57 : logLeNatAbs (S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b))) ≤ 0 := by
      rcases le_max_iff.1 hc4Impl with h | h
      · have L := absurdNotLeLe_4 (pow_ne_zero 14 hJ') h
        rw [powEqMul_104 hJ', powEqMul_104 memComplSingletonIff] at L
        push_cast at L
        linarith
      · have L := absurdNotLeLe_4 (pow_ne_zero 14 hJ') h
        rw [powEqMul_104 hJ', valueEqZero_15] at L
        push_cast at L
        linarith
    have hSwapApplyDef_20 := (Lt hT).1
    apply xLtY hPointSubmoduleNeValuation
    rw [map_mul, map_div₀, h7, div_one, map_mul, mulEqAdd_110 memComplSingletonIff (mul_ne_zero hT' hJ'),
      mulEqAdd_110 hT' hJ']
    linarith
  have hD := fun hne0 => pointSubmoduleStrictBound_2 hu S hN hZImpl hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) hne0
  rw [ite_eq_right hn0Impl] at hD
  have hX1 : S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7)) <
      S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) := by
    by_cases hne0 : pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) = pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7)
    · rw [hne0, sub_self, map_zero]; exact zero_lt_iff.2 hPointSubmoduleNeValuation
    · exact xLtY hPointSubmoduleNeValuation (hD hne0)
  by_cases ecInProof_3 : pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0 = 0
  · rw [sub_eq_zero.1 ecInProof_3]
  have hsum : pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0 =
      (pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7)) +
      (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) := by ring
  have hlt : S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq S.finsuppStrictBound b) (1 / 7) - pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) <
      S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact powIdentity_1167 S d _ _ _ (mul_ne_zero (hNeInProof 0) (hNeInProof 1)) hY0Impl
    (withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 ecInProof_3) hPointSubmoduleNeValuation (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt)

theorem mulEqAdd_179 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem withZeroNeZeroIffExistsEq_6 {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem subIdentity_209 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, mulEqAdd_179 ha (inv_ne_zero hb), withZeroNeZeroIffExistsEq_6 hb, sub_eq_add_neg]

theorem powEqMul_110 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_179 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem ltOfLtOfLeZeroLtIffLe {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem lamIdentity_139 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + tA D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + tA D a) ∧
    tA D (a ∘ swap (0 : Fin 4) 1) = -tA D a / (1 + tA D a) ∧
    D (tA D (a ∘ swap (0 : Fin 4) 1)) = -D (tA D a) / (1 + tA D a) ^ 2 := by
  have isHomogeneousTotalDegree_4 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, subringIdentity]; field_simp
  have hCastSuccIdentity : D (a 0 / a 1) = tA D a * lam D a * (a 0 / a 1) := by
    simp only [tA, subringIdentity]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + tA D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, isHomogeneousTotalDegree_4, hCastSuccIdentity]
    field_simp
  have ht' : tA D (a ∘ swap (0 : Fin 4) 1) = -tA D a / (1 + tA D a) := by
    rw [show tA D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, hCastSuccIdentity]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem pointSubmoduleLeMax_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (tA D c) ≤ 1) :
    w (pointSubmodule_2 D δ' c k - pointSubmodule_2 D δ c k) ≤ w 2 * max (w (tA D c)) (w (D (tA D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have isHomogeneousTotalDegree_4 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, subringIdentity]; field_simp
  have hCastSuccIdentity : D (c 0 / c 1) = tA D c * lam D c * (c 0 / c 1) := by
    simp only [tA, subringIdentity]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : pointSubmodule_2 D δ' c k - pointSubmodule_2 D δ c k = e (tA D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (tA D c) / lam D c) + k * tA D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * tA D c) := by
    simp only [pointSubmodule_2, mvPolynomialInProof_56, jjImpl, symbol, he, isHomogeneousTotalDegree_4, hCastSuccIdentity]
    field_simp
    ring
  rw [key]
  have discriminantDeriv : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have factorialBoundIdentity : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (tA D c) ≤ w 2 * max (w (tA D c)) (w (D (tA D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' discriminantDeriv (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * tA D c) ≤ w 2 :=
      Valuation.map_sub_le _ factorialBoundIdentity (by
        rw [map_mul]; exact (mul_le_mul' discriminantDeriv ht).trans (le_of_eq (mul_one _)))
    calc w k * w (tA D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * tA D c)
        ≤ 1 * w (tA D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (tA D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem pointSubmoduleLeMax_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (hw2Impl : w 2 < 1)
    (hOneIdentity_26 : w 7 = 1) (hT : w (tA D a) < 1) (hJImpl : w (mvPolynomialInProof_56 D δ a) ≤ 1) :
    w (pointSubmodule_2 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + pointSubmodule_2 D δ a 0) ≤
      max (w (pointSubmodule_2 D δ a 0) * w (tA D a)) (w 2 * max (w (tA D a)) (w (D (tA D a) / lam D a))) := by
  have hX1 : w (1 + tA D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have hClosedBallMembership : 1 + tA D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lamIdentity_139 D a h0 h1 h3 hl hClosedBallMembership
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at hOneIdentity_26; exact zero_ne_one hOneIdentity_26
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have isHomogeneousTotalDegree_4 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, subringIdentity]; field_simp
  have hCastSuccIdentity : D (a 0 / a 1) = tA D a * lam D a * (a 0 / a 1) := by
    simp only [tA, subringIdentity]; field_simp
  have haddImpl := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at haddImpl hmul
  have hValueNonneg : δ 0 = 0 := by
    have h' := haddImpl 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-tA D a / (1 + tA D a)) =
      e1 - δ (tA D a) / (1 + tA D a) ^ 2 ∧ w e1 ≤ w 2 * w (tA D a) := by
    have hwy : w (-tA D a / (1 + tA D a)) = w (tA D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have distInProof_15 : -tA D a / (1 + tA D a) * (1 + tA D a) = -tA D a := by field_simp
    have m1 := hmul (-tA D a / (1 + tA D a)) (1 + tA D a)
    have a1 := haddImpl (tA D a) (-tA D a)
    have a2 := haddImpl 1 (tA D a)
    rw [distInProof_15, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-tA D a / (1 + tA D a)) + δ (tA D a) / (1 + tA D a) ^ 2, by ring, ?_⟩
    generalize δ (-tA D a / (1 + tA D a)) = valueEqZero_14 at m1 ⊢
    generalize δ (-tA D a) = zilberPinkConjectureEqToL at m1 a1 ⊢
    generalize δ (1 + tA D a) = swapApplyDef_4 at m1 a2 ⊢
    generalize δ (tA D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : valueEqZero_14 + dX / (1 + tA D a) ^ 2 = -((0 - dX - zilberPinkConjectureEqToL) + -tA D a / (1 + tA D a) * d1 +
        -tA D a / (1 + tA D a) * (swapApplyDef_4 - d1 - dX) + (zilberPinkConjectureEqToL - -tA D a / (1 + tA D a) * swapApplyDef_4 -
        (1 + tA D a) * valueEqZero_14)) / (1 + tA D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (tA D a) = w (tA D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, he2Impl, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨e3Impl, hExpIdentity_2, coeffInProof_53⟩ : ∃ e3Impl, δ (a 0 / a 1)⁻¹ = (e3Impl - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w e3Impl ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have e1' : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0Impl : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : pointSubmodule_2 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (tA D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (tA D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * tA D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [pointSubmodule_2, mvPolynomialInProof_56, jjImpl]; rw [e1', e0Impl]
  have key : pointSubmodule_2 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + pointSubmodule_2 D δ a 0 =
      pointSubmodule_2 D δ a 0 * (tA D a * (2 + tA D a) / (1 + tA D a) ^ 2) +
      2 * mvPolynomialInProof_56 D δ a * (D (tA D a) / lam D a / (1 + tA D a) + tA D a / 7) / (1 + tA D a) ^ 2 +
      (e1 + e2 * (D (tA D a) / lam D a) / (1 + tA D a) ^ 3 +
        1 / 7 * (-tA D a / (1 + tA D a)) * (e3Impl + e2 * tA D a / (1 + tA D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, he2Impl, hExpIdentity_2, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [isHomogeneousTotalDegree_4, hCastSuccIdentity]
    simp only [pointSubmodule_2, mvPolynomialInProof_56, jjImpl, symbol, isHomogeneousTotalDegree_4, hCastSuccIdentity]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + tA D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (tA D a) ≤ w 2 * max (w (tA D a)) (w (D (tA D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have hIsCoprimeEqOfMulLeftRight : w 2 * w (D (tA D a) / lam D a) ≤
      w 2 * max (w (tA D a)) (w (D (tA D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have depInProof_132 : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, hOneIdentity_26, div_one]
  have hDerivativeIdentity_3 : w (-tA D a / (1 + tA D a)) = w (tA D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ hw2Impl.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (tA D a) / lam D a / (1 + tA D a) + tA D a / 7) ≤
        max (w (tA D a)) (w (D (tA D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, hOneIdentity_26, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl hJImpl) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans hIsCoprimeEqOfMulLeftRight
    · rw [map_mul, map_mul, depInProof_132, one_mul, hDerivativeIdentity_3]
      have hs : w (e3Impl + e2 * tA D a / (1 + tA D a)) ≤ w 2 := Valuation.map_add_le _ coeffInProof_53 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem pointSubmoduleIdentity_9 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b))
    (valuationInProof_93 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) = S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1))
    (hlt : S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0))
    (hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : sumIdentityUnfoldEq S.finsuppStrictBound b = a at hs valuationInProof_93 hlt h3 hz ⊢
  have hnt : ¬ S.finsuppStrictBound (a 0) < S.finsuppStrictBound (a 1) := by rw [valuationInProof_93]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have hbnImpl : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [sumIdentityUnfoldEq, Function.comp_apply]; exact hbnImpl _
  have hwn : ∀ x : F, x ≠ 0 → S.finsuppStrictBound x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a 3) := by
    have h' := memConsNotMemNilEq S.finsuppStrictBound u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have hle3 : ∀ i, S.finsuppStrictBound (a i) ≤ S.finsuppStrictBound (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i)
  have hOne := hN.2.2.2.2.2.1
  have argumentInProof_16 : SubDegLowFlagData D S.finsuppStrictBound S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact hOne.2.2.1
    · rw [← ha, List.mem_singleton.1 h, finCasesEquivEq_5]; exact hOne.2.2.2
  obtain ⟨expInProof_149, -, hAevalIdentity_15, hSizeIdentity, -⟩ := argumentInProof_16 hnA.symm
  have hr : S.finsuppStrictBound (a 0 / a 1) = 1 := by rw [map_div₀, valuationInProof_93, div_self (hwn _ (han 1))]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hSwapApplyDef_24 := hwn 2 ofMulPow_2
  have hPowEqU : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 ^ 3 := by rw [← map_pow]; norm_num
  have hOneIdentity_26 : S.finsuppStrictBound 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, hPowEqU]; exact pow_lt_one' hw2Impl (by norm_num)
  have hJImpl : S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' hw2Impl.le 7)] at hSizeIdentity
    exact (pow_le_one_iff (by norm_num)).1 hSizeIdentity
  rw [map_mul, hr, one_mul, map_pow] at hAevalIdentity_15
  have logInProof_161 : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ S.finsuppStrictBound (a 0 * a 1 * pointSubmodule_2 D S.δ0 a 0 ^ 4) / S.finsuppStrictBound (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [maxMatrix, maxInProof] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have locInProof_66 : S.finsuppStrictBound (a 0 * a 1 * a 3 * adjoinEqA D a 1 ^ 4 / a 2 ^ 3) ≤ S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 := by
    have h' := hZImpl.1
    rw [hz] at h'
    simp only [finCasesExacts] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have hTBound_3 := hN.2.2.2.2.1
  have hY0Impl : pointSubmodule_2 D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at logInProof_161
    exact mul_ne_zero (pow_ne_zero _ hSwapApplyDef_24) (pow_ne_zero _ hΘ) (le_antisymm logInProof_161 zero_le)
  have hValueNonneg : S.δ0 0 = 0 := by
    have h' := S.subgroupEquivIdentity.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply hY0Impl
    simp only [pointSubmodule_2, tA, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, hValueNonneg]
  have l2Impl : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h' := withZeroNeZeroIffExistsLt hSwapApplyDef_24 one_ne_zero (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hw2Impl
    rwa [valueEqZero_15] at h'
  have hValueNegIdentity_2 : logLeNatAbs Θ < 0 := valueNeg_2 hΘ hN.2.2.2.1 hTBound_3
  have kappa9Impl : logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (a 1)) - logLeNatAbs (S.finsuppStrictBound (a 3)) := by
    have h' := ltOfLtOfLeZeroLtIffLe hΘ expInProof_149
    rwa [map_div₀, subIdentity_209 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have hLogIdentity_59 : logLeNatAbs (S.finsuppStrictBound (a 1)) ≤ logLeNatAbs (S.finsuppStrictBound (a 3)) := ltOfLtOfLeZeroLtIffLe (hwn _ (han 1)) (hle3 1)
  have l23 : logLeNatAbs (S.finsuppStrictBound (a 2)) ≤ logLeNatAbs (S.finsuppStrictBound (a 3)) := ltOfLtOfLeZeroLtIffLe (hwn _ (han 2)) (hle3 2)
  have hInjectiveDistinct : logLeNatAbs (S.finsuppStrictBound (a 0)) = logLeNatAbs (S.finsuppStrictBound (a 1)) := by rw [valuationInProof_93]
  have naturalInProof_2 : 4 * logLeNatAbs (S.finsuppStrictBound 2) + 2 * logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (a 0)) + logLeNatAbs (S.finsuppStrictBound (a 1)) +
      4 * logLeNatAbs (S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0)) - 2 * logLeNatAbs (S.finsuppStrictBound (a 3)) := by
    have h' := ltOfLtOfLeZeroLtIffLe (mul_ne_zero (pow_ne_zero _ hSwapApplyDef_24) (pow_ne_zero _ hΘ)) logInProof_161
    simp (disch := simp [hSwapApplyDef_24, hΘ, han, hY0Impl, Valuation.zero_iff, ofMulPow_2]) only [map_mul,
      map_pow, mulEqAdd_179, subIdentity_209, powEqMul_110] at h'
    push_cast at h'; linarith
  have locInProof_64 : tA D a ≠ 0 → (7 * logLeNatAbs (S.finsuppStrictBound (tA D a)) ≤ 7 * logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs Θ -
      3 * (logLeNatAbs (S.finsuppStrictBound (a 1)) - logLeNatAbs (S.finsuppStrictBound (a 3))) ∨ 7 * logLeNatAbs (S.finsuppStrictBound (tA D a)) ≤ 7 * logLeNatAbs Θ) := by
    intro hT0Impl
    rcases le_total (S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 / S.finsuppStrictBound (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at hAevalIdentity_15
      right
      have h' := ltOfLtOfLeZeroLtIffLe (pow_ne_zero _ (hwn _ hT0Impl)) hAevalIdentity_15
      rw [powEqMul_110 (hwn _ hT0Impl), powEqMul_110 hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at hAevalIdentity_15
      left
      have h' := ltOfLtOfLeZeroLtIffLe (pow_ne_zero _ (hwn _ hT0Impl)) hAevalIdentity_15
      simp (disch := simp [hSwapApplyDef_24, hΘ, han, hT0Impl, Valuation.zero_iff, ofMulPow_2]) only [map_div₀,
        mulEqAdd_179, subIdentity_209, powEqMul_110] at h'
      push_cast at h'; linarith
  have hSubmoduleLeH : S.finsuppStrictBound (tA D a) < 1 := by
    by_cases hT0Impl : tA D a = 0
    · rw [hT0Impl, map_zero]; exact zero_lt_one
    · apply xLtY one_ne_zero
      rw [valueEqZero_15]
      rcases locInProof_64 hT0Impl with h | h <;> linarith
  have hTY : S.finsuppStrictBound 2 * S.finsuppStrictBound (tA D a) < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0) := by
    by_cases hT0Impl : tA D a = 0
    · rw [hT0Impl, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ hY0Impl)
    · apply xLtY (hwn _ hY0Impl)
      rw [mulEqAdd_179 hSwapApplyDef_24 (hwn _ hT0Impl)]
      rcases locInProof_64 hT0Impl with h | h <;> linarith
  have hZY : S.finsuppStrictBound 2 * S.finsuppStrictBound (adjoinEqA D a 1) < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0) := by
    by_cases hZ0 : adjoinEqA D a 1 = 0
    · rw [hZ0, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ hY0Impl)
    · apply xLtY (hwn _ hY0Impl)
      rw [mulEqAdd_179 hSwapApplyDef_24 (hwn _ hZ0)]
      have h' := ltOfLtOfLeZeroLtIffLe (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ hZ0)) (pow_ne_zero _ (han 2)))) locInProof_66
      simp (disch := simp [hSwapApplyDef_24, hΘ, han, hZ0, Valuation.zero_iff, ofMulPow_2]) only [map_mul, map_div₀,
        map_pow, mulEqAdd_179, subIdentity_209, powEqMul_110] at h'
      push_cast at h'; linarith
  have hQ : S.finsuppStrictBound (D (tA D a) / lam D a) ≤ max (S.finsuppStrictBound (adjoinEqA D a 1)) (S.finsuppStrictBound (tA D a)) := by
    have e : D (tA D a) / lam D a = adjoinEqA D a 1 - tA D a - tA D a ^ 2 := by simp only [adjoinEqA]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' hSubmoduleLeH.le).trans (le_max_right _ _)
  have matrixInProof_88 : S.finsuppStrictBound 2 * max (S.finsuppStrictBound (tA D a)) (S.finsuppStrictBound (D (tA D a) / lam D a)) <
      S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0) := by
    rcases le_total (S.finsuppStrictBound (tA D a)) (S.finsuppStrictBound (D (tA D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.finsuppStrictBound (adjoinEqA D a 1)) (S.finsuppStrictBound (tA D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact hZY
    · rw [max_eq_left h]; exact hTY
  have logInProof_158 : S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0) * S.finsuppStrictBound (tA D a) < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ hY0Impl)) hSubmoduleLeH
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.finsuppStrictBound (1 + tA D a) = 1 := Valuation.map_one_add_of_lt _ hSubmoduleLeH
  have hClosedBallMembership : 1 + tA D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := lamIdentity_139 D a (han 0) (han 1) (han 3) hl hClosedBallMembership
  have hT'' : S.finsuppStrictBound (tA D (a ∘ swap (0 : Fin 4) 1)) = S.finsuppStrictBound (tA D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have hAevalDistinct_6 : S.finsuppStrictBound (D (tA D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.finsuppStrictBound (D (tA D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := pointSubmoduleLeMax_6 S.finsuppStrictBound S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl hClosedBallMembership) ofMulPow_2 (1 / 7) (by rw [map_div₀, map_one, hOneIdentity_26, div_one])
    (by rw [hT'']; exact hSubmoduleLeH.le)
  rw [hT'', hAevalDistinct_6] at hc
  have hm := pointSubmoduleLeMax_9 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity a (han 0) (han 1) (han 3) hl ofMulPow_2 hw2Impl hOneIdentity_26 hSubmoduleLeH hJImpl
  have hsum : S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + pointSubmodule_2 D S.δ0 a 0) <
      S.finsuppStrictBound (pointSubmodule_2 D S.δ0 a 0) := by
    rw [show pointSubmodule_2 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + pointSubmodule_2 D S.δ0 a 0 =
      (pointSubmodule_2 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - pointSubmodule_2 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (pointSubmodule_2 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + pointSubmodule_2 D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc matrixInProof_88) (lt_of_le_of_lt hm (max_lt logInProof_158 matrixInProof_88))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : pointSubmodule_2 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + pointSubmodule_2 D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [powIdentity_1167 S d (a 0 * a 1) _ (-pointSubmodule_2 D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 hY0Impl) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hE) (hwn _ hY0Impl) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hsum

theorem mulEqAdd_79 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem withZeroNeZeroIffExistsEq_7 {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold logLeNatAbs
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem subIdentity_301 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, mulEqAdd_79 ha (inv_ne_zero hb), withZeroNeZeroIffExistsEq_7 hb, sub_eq_add_neg]

theorem powEqMul_50 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_79 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem absurdNotLeLe_5 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  by_contra h'
  exact absurd h (not_le.2 (xLtY ha (lt_of_not_ge h')))

theorem pointSubmoduleEqMul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (naturalInProof_38 δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    pointSubmodule_2 D naturalInProof_38 u (1 / 7) - pointSubmodule_2 D δ0 u (1 / 7) =
      (naturalInProof_38 (tA D u) - δ0 (tA D u) - φ * D (tA D u)) -
      (naturalInProof_38 (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (adjoinEqA D u (1 / 7) - tA D u) +
      1 / 7 * tA D u * ((naturalInProof_38 (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have isHomogeneousTotalDegree_4 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have hCastSuccIdentity : D (u 0 / u 1) = tA D u * lam D u * (u 0 / u 1) := by
    rw [show tA D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [pointSubmodule_2, adjoinEqA, mvPolynomialInProof_56, jjImpl, symbol]
  rw [isHomogeneousTotalDegree_4, hCastSuccIdentity]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem pointSubmoduleIdentity_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hz : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b))
    (hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b)
        (hc : (S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b
        1)))
    (ht : ¬ S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≤ 1) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  set c := sumIdentityUnfoldEq S.finsuppStrictBound b with hCEqAdd
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have complexInProof_10 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [existsFrameFlat, hu.ne]
  have hcneImpl : ∀ i, c i ≠ 0 := fun i => by
    simp only [hCEqAdd, sumIdentityUnfoldEq, Function.comp]; exact complexInProof_10 _
  have hw : ∀ i, S.finsuppStrictBound (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hcneImpl i)
  have hnA : maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 3) := by
    have hA := memConsNotMemNilEq S.finsuppStrictBound u b hb
    rw [← hCEqAdd] at hA
    rw [hA, h3]
  have hle3 : ∀ i, S.finsuppStrictBound (c i) ≤ S.finsuppStrictBound (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have argumentInProof_16 : SubDegLowFlagData D S.finsuppStrictBound S.δ0 c Θ := by
    have hOne := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [hCEqAdd, h]; exact hOne.2.2.1
    · rw [hCEqAdd, List.mem_singleton.1 h, finCasesEquivEq_5]; exact hOne.2.2.2
  obtain ⟨hx, -, h7, -⟩ := argumentInProof_16 hnA.symm
  have hRootNeValuation : S.finsuppStrictBound (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 ofMulPow_2
  have hsmImpl : S.finsuppStrictBound (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h := withZeroNeZeroIffExistsLt hRootNeValuation one_ne_zero (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hsmImpl
    rwa [valueEqZero_15] at h
  have hFrameIdentity_4 : Θ ≠ 0 := hN.2.2.1
  have hLBound_3 : logLeNatAbs Θ < 0 := valueNeg_2 hFrameIdentity_4 hN.2.2.2.1 hN.2.2.2.2.1
  set t := tA D c with htdef
  have hlt1 : 1 < S.finsuppStrictBound t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at hlt1; exact absurd hlt1 (not_lt.2 zero_le)
  have htwImpl : S.finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < logLeNatAbs (S.finsuppStrictBound t) := by
    have h := withZeroNeZeroIffExistsLt one_ne_zero htwImpl (by rw [S.hPrimrecSuccEqZero, normRightCongrRight]) hlt1
    rwa [valueEqZero_15] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [htdef, tA, h0, div_zero]
  have hxl : logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (c 1)) - logLeNatAbs (S.finsuppStrictBound (c 3)) := by
    have h := absurdNotLeLe_5 hFrameIdentity_4 hx
    rwa [map_div₀, subIdentity_301 (hw 1) (hw 3)] at h
  have h13 : logLeNatAbs (S.finsuppStrictBound (c 1)) ≤ logLeNatAbs (S.finsuppStrictBound (c 3)) := absurdNotLeLe_5 (hw 1) (hle3 1)
  have h23 : logLeNatAbs (S.finsuppStrictBound (c 2)) ≤ logLeNatAbs (S.finsuppStrictBound (c 3)) := absurdNotLeLe_5 (hw 2) (hle3 2)
  have hq : S.finsuppStrictBound (c 1) / S.finsuppStrictBound (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have hMulLeMulOfNonnegLeftIdentity : logLeNatAbs (S.finsuppStrictBound (c 0)) - logLeNatAbs (S.finsuppStrictBound (c 1)) + 7 * logLeNatAbs (S.finsuppStrictBound t) ≤
        7 * logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs Θ - 3 * (logLeNatAbs (S.finsuppStrictBound (c 1)) - logLeNatAbs (S.finsuppStrictBound (c 3))) ∨
      logLeNatAbs (S.finsuppStrictBound (c 0)) - logLeNatAbs (S.finsuppStrictBound (c 1)) + 7 * logLeNatAbs (S.finsuppStrictBound t) ≤ 7 * logLeNatAbs Θ := by
    have hAlgebraMapNeZero : S.finsuppStrictBound (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (hcneImpl 0) (hcneImpl 1)) (pow_ne_zero _ htne))
    have hL : logLeNatAbs (S.finsuppStrictBound (c 0 / c 1 * t ^ 7)) =
        logLeNatAbs (S.finsuppStrictBound (c 0)) - logLeNatAbs (S.finsuppStrictBound (c 1)) + 7 * logLeNatAbs (S.finsuppStrictBound t) := by
      rw [map_mul, map_div₀, map_pow,
        mulEqAdd_79 (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ htwImpl),
        subIdentity_301 (hw 0) (hw 1), powEqMul_50 htwImpl]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := absurdNotLeLe_5 hAlgebraMapNeZero h
      rw [hL, map_div₀, subIdentity_301 (mul_ne_zero (pow_ne_zero _ hRootNeValuation) (pow_ne_zero _ hFrameIdentity_4))
        (pow_ne_zero _ hq), mulEqAdd_79 (pow_ne_zero _ hRootNeValuation) (pow_ne_zero _ hFrameIdentity_4),
        powEqMul_50 hRootNeValuation, powEqMul_50 hFrameIdentity_4, powEqMul_50 hq,
        subIdentity_301 (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := absurdNotLeLe_5 hAlgebraMapNeZero h
      rw [hL, powEqMul_50 hFrameIdentity_4] at h'
      push_cast at h'; linarith
  have hstr : S.finsuppStrictBound (c 0) < S.finsuppStrictBound (c 1) :=
    xLtY (hw 1) (by rcases hMulLeMulOfNonnegLeftIdentity with h | h <;> linarith)
  have hHahnSeriesIdentity := hY.1
  rw [← hmax] at hHahnSeriesIdentity
  simp only [maxMatrix, maxInProof, ← hCEqAdd] at hHahnSeriesIdentity
  rw [if_pos hstr, hnA] at hHahnSeriesIdentity
  set y0Impl := pointSubmodule_2 D S.δ0 c (1 / 7) with pointSubmodule_6
  have hy0 : y0Impl ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at hHahnSeriesIdentity
    exact (mul_ne_zero (pow_ne_zero _ hRootNeValuation) (pow_ne_zero _ hFrameIdentity_4)) (le_antisymm hHahnSeriesIdentity zero_le)
  have hValuationDistinct_56 : S.finsuppStrictBound y0Impl ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have logInProof_161 : 4 * logLeNatAbs (S.finsuppStrictBound 2) + 2 * logLeNatAbs Θ ≤ logLeNatAbs (S.finsuppStrictBound (c 0)) + logLeNatAbs (S.finsuppStrictBound (c 1)) + 4 * logLeNatAbs (S.finsuppStrictBound y0Impl) -
      2 * logLeNatAbs (S.finsuppStrictBound (c 3)) := by
    have hNeInProof : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hRootNeValuation) (pow_ne_zero _ hFrameIdentity_4)
    have h' := absurdNotLeLe_5 hNeInProof hHahnSeriesIdentity
    rw [map_mul, map_mul, map_pow,
      subIdentity_301 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hValuationDistinct_56))
        (pow_ne_zero _ (hw 3)),
      mulEqAdd_79 (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ hValuationDistinct_56),
      mulEqAdd_79 (hw 0) (hw 1), powEqMul_50 hValuationDistinct_56, powEqMul_50 (hw 3),
      mulEqAdd_79 (pow_ne_zero _ hRootNeValuation) (pow_ne_zero _ hFrameIdentity_4), powEqMul_50 hRootNeValuation,
      powEqMul_50 hFrameIdentity_4] at h'
    push_cast at h'; linarith
  have hZ1 := hZImpl.1
  rw [hz] at hZ1
  simp only [finCasesExacts] at hZ1
  rw [if_pos hstr] at hZ1
  set z := adjoinEqA D c (1 / 7) with ratFunc_83
  have h8Impl : S.finsuppStrictBound (8 : F) = S.finsuppStrictBound 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have locInProof_66 : z ≠ 0 → logLeNatAbs (S.finsuppStrictBound (c 0)) + logLeNatAbs (S.finsuppStrictBound (c 1)) + logLeNatAbs (S.finsuppStrictBound (c 3)) + 4 * logLeNatAbs (S.finsuppStrictBound z) -
      3 * logLeNatAbs (S.finsuppStrictBound (c 2)) ≤ 4 * logLeNatAbs (S.finsuppStrictBound 2) + 2 * logLeNatAbs Θ := by
    intro hz0Impl
    have hzw : S.finsuppStrictBound z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0Impl
    have hNeInProof : S.finsuppStrictBound (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hcneImpl 0)
        (hcneImpl 1)) (hcneImpl 3)) (pow_ne_zero _ hz0Impl)) (pow_ne_zero _ (hcneImpl 2)))
    have h' := absurdNotLeLe_5 hNeInProof hZ1
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      subIdentity_301 (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      mulEqAdd_79 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      mulEqAdd_79 (mul_ne_zero (hw 0) (hw 1)) (hw 3), mulEqAdd_79 (hw 0) (hw 1),
      powEqMul_50 hzw, powEqMul_50 (hw 2),
      mulEqAdd_79 (pow_ne_zero _ hRootNeValuation) (pow_ne_zero _ hFrameIdentity_4),
      powEqMul_50 hRootNeValuation, powEqMul_50 hFrameIdentity_4] at h'
    push_cast at h'; linarith
  have hA : S.finsuppStrictBound 2 * S.finsuppStrictBound t < S.finsuppStrictBound y0Impl := by
    apply xLtY hValuationDistinct_56
    rw [mulEqAdd_79 hRootNeValuation htwImpl]
    rcases hMulLeMulOfNonnegLeftIdentity with h | h <;> linarith
  have hB : S.finsuppStrictBound 2 * S.finsuppStrictBound z < S.finsuppStrictBound y0Impl := by
    by_cases hz0Impl : z = 0
    · rw [hz0Impl, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm hValuationDistinct_56)
    · have hzw : S.finsuppStrictBound z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0Impl
      apply xLtY hValuationDistinct_56
      rw [mulEqAdd_79 hRootNeValuation hzw]
      have := locInProof_66 hz0Impl
      linarith
  have hMulVecEqZero : S.finsuppStrictBound 2 * max (S.finsuppStrictBound t) (S.finsuppStrictBound z) < S.finsuppStrictBound y0Impl := by
    rcases max_choice (S.finsuppStrictBound t) (S.finsuppStrictBound z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.finsuppStrictBound ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.finsuppStrictBound 2 := by
    intro g hg
    have hEvalEqZero : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) * (S.finsuppStrictBound g)⁻¹
        ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g * (S.finsuppStrictBound g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.finsuppStrictBound 2 := mul_inv_cancel_right₀ hEvalEqZero _
  have hSwapApplyDef_29 : S.finsuppStrictBound (1 / 7 : F) = 1 := by
    have hMulLeMulOfNonnegRightIdentity_34 : (7 : F) = 8 + (-1) := by norm_num
    have hValuationIdentity_75 : S.finsuppStrictBound (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have hMvPolynomialIdentity_29 : S.finsuppStrictBound (7 : F) = 1 := by
      rw [hMulLeMulOfNonnegRightIdentity_34, Valuation.map_add_eq_of_lt_right, hValuationIdentity_75]
      rw [hValuationIdentity_75, h8Impl]
      exact pow_lt_one₀ zero_le hsmImpl (by norm_num)
    rw [map_div₀, map_one, hMvPolynomialIdentity_29, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (hcneImpl 0) (hcneImpl 1)
  have listHeightLog : c 1 / c 3 ≠ 0 := div_ne_zero (hcneImpl 1) (hcneImpl 3)
  have hbound : S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) c (1 / 7) - y0Impl) ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound t) (S.finsuppStrictBound z) := by
    rw [pointSubmodule_6, pointSubmoduleEqMul D (S.δ d) S.δ0 φ c ofMulPow_2 hg0 listHeightLog hl, ← htdef, ← ratFunc_83]
    have coefficientNormInProof : S.finsuppStrictBound (S.δ d t - S.δ0 t - φ * D t) ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound t) (S.finsuppStrictBound z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have hT2Impl : S.finsuppStrictBound ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound t) (S.finsuppStrictBound z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ listHeightLog) (Valuation.map_sub _ _ _)
    have coefficientNormMvPolynomial : S.finsuppStrictBound (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound t) (S.finsuppStrictBound z) := by
      rw [map_mul, map_mul, hSwapApplyDef_29, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le coefficientNormInProof hT2Impl)) coefficientNormMvPolynomial)
  rw [hs, if_pos (hc.2 hstr), if_pos hstr]
  by_cases hE : pointSubmodule_2 D (S.δ d) c (1 / 7) - y0Impl = 0
  · rw [sub_eq_zero.1 hE]
  · have padicValNatInProof_3 : S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) c (1 / 7) - y0Impl) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : logLeNatAbs (S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) c (1 / 7) - y0Impl)) < logLeNatAbs (S.finsuppStrictBound y0Impl) :=
      withZeroNeZeroIffExistsLt padicValNatInProof_3 hValuationDistinct_56 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (hbound.trans_lt hMulVecEqZero)
    have hd := addIdentity_360 S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← pointSubmodule_6]
    simp only [map_mul, map_pow, hd]

theorem powIdentity_1041 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem unfoldEquivEq_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((sumIdentityUnfoldEq w v 0 = v 0 ∧ sumIdentityUnfoldEq w v 1 = v 1) ∨ (sumIdentityUnfoldEq w v 0 = v 1 ∧ sumIdentityUnfoldEq w v 1 = v 0)) ∧
    ((sumIdentityUnfoldEq w v 2 = v 2 ∧ sumIdentityUnfoldEq w v 3 = v 3) ∨ (sumIdentityUnfoldEq w v 2 = v 3 ∧ sumIdentityUnfoldEq w v 3 = v 2)) := by
  unfold sumIdentityUnfoldEq
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem lamEqAdd_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * adjoinEqA D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [powIdentity_1041 D _ _ h3, h, zero_div]
  have hlam : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam subringIdentity; rw [powIdentity_1041 D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : tA D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold tA; rw [hlam]; unfold subringIdentity; rw [powIdentity_1041 D _ _ h1]; field_simp
  have hEquivEqPow : D (tA D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, powIdentity_1041 D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold adjoinEqA
  rw [hEquivEqPow, htA, hlam]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem powIdentity_882 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (hNeInProof : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * adjoinEqA D v 1 ^ 4 / v 2 ^ 3 =
      existsFrameFlat v 0 * existsFrameFlat v 1 * existsFrameFlat v 3 * adjoinEqA D (existsFrameFlat v) 1 ^ 4 / existsFrameFlat v 2 ^ 3 := by
  have a0 : existsFrameFlat v 0 = v 2 := rfl
  have a1 : existsFrameFlat v 1 = v 3 := rfl
  have a2 : existsFrameFlat v 2 = v 0 := rfl
  have a3 : existsFrameFlat v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [powIdentity_1041 D _ _ (hNeInProof 3), h, zero_div]
  have hl' : D (existsFrameFlat v 1 / existsFrameFlat v 3) ≠ 0 := by
    rw [a1, a3, powIdentity_1041 D _ _ (hNeInProof 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (hNeInProof 1))
    intro h; apply hq; linear_combination -h
  have hlam : lam D v ≠ 0 := by
    unfold lam subringIdentity; exact div_ne_zero hl (div_ne_zero (hNeInProof 1) (hNeInProof 3))
  have expInProof_154 : lam D (existsFrameFlat v) = -lam D v := by
    unfold lam subringIdentity
    rw [a1, a3, powIdentity_1041 D _ _ (hNeInProof 1), powIdentity_1041 D _ _ (hNeInProof 3)]
    field_simp
    ring
  have e1 := lamEqAdd_3 D v (hNeInProof 0) (hNeInProof 1) (hNeInProof 3) hl
  have e2 := lamEqAdd_3 D (existsFrameFlat v) (hNeInProof 2) (hNeInProof 3) (hNeInProof 1) hl'
  rw [a0, a1, a3] at e2
  have hv2Impl : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have hD2Impl : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [hv2Impl]; simp only [map_neg, map_add]
  have hAddIdentity_220 : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [hD2Impl]; simp only [map_neg, map_add]
  rw [hAddIdentity_220, hD2Impl] at e2
  have hz1Impl : adjoinEqA D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 3, hlam]
  have hz2 : adjoinEqA D (existsFrameFlat v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (existsFrameFlat v) ^ 3) := by
    rw [← e2, expInProof_154]; field_simp [hNeInProof 2, hNeInProof 1, hNeInProof 3, hlam]
  rw [hz1Impl, hz2, a0, a1, a2, a3, expInProof_154]
  rw [hv2Impl]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := hv2Impl ▸ hNeInProof 2
  field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 3, hlam, h2']
  ring

theorem pointSubmoduleIdentity_25 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
        (h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u)
    (hz : ¬ zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b)) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have hNeInProof := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have hnnInProof_2 : S.finsuppStrictBound (b 2 + b 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have valuationInProof_93 : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
    by_contra h23
    have haddImpl := Valuation.map_add_of_distinct_val S.finsuppStrictBound h23
    rw [haddImpl] at hnnInProof_2
    rcases (unfoldEquivEq_3 S.finsuppStrictBound b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at hnnInProof_2
    · exact absurd (le_max_right _ _) (not_le.2 hnnInProof_2)
    · exact absurd (le_max_left _ _) (not_le.2 hnnInProof_2)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold zzImpl at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true valuationInProof_93)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz valuationInProof_93
    have h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := valuationInProof_93
    unfold zzImpl at hz
    rw [finCasesEquivEq_5] at hz
    split_ifs at hz with h23
    · apply hz
      set s := sumIdentityUnfoldEq S.finsuppStrictBound u with hsdef
      have hLtIrreflStrictBound := unfoldEquivEq_3 S.finsuppStrictBound u
      rw [← hsdef] at hLtIrreflStrictBound
      have hs0 : ¬ S.finsuppStrictBound (s 0) < S.finsuppStrictBound (s 1) := by
        rcases hLtIrreflStrictBound.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h01Impl] <;> exact lt_irrefl _
      have hs2Impl : ¬ S.finsuppStrictBound (existsFrameFlat s 0) < S.finsuppStrictBound (existsFrameFlat s 1) := by
        show ¬ S.finsuppStrictBound (s 2) < S.finsuppStrictBound (s 3)
        rcases hLtIrreflStrictBound.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases hLtIrreflStrictBound.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hLtIrreflStrictBound.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [hsdef]
        simp only [sumIdentityUnfoldEq, Function.comp_apply]
        exact hNeInProof _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have hz0Impl : lam D s = 0 := by unfold lam subringIdentity; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← hsdef, hz0Impl, map_zero]
      unfold finCasesExacts
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false hs2Impl)]
      exact congrArg S.finsuppStrictBound (powIdentity_882 D s hss hsn hl)
    · exact hz rfl

theorem sumEqZero_47 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, existsFrameFlat u]) : ∑ i, sumIdentityUnfoldEq w b i = 0 := by
  have hb0Impl : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [existsFrameFlat]
      simp; linear_combination hu
  unfold sumIdentityUnfoldEq
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination hb0Impl

theorem unfoldEquivLe_4 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sumIdentityUnfoldEq w b 0) ≤ w (sumIdentityUnfoldEq w b 1) ∧ w (sumIdentityUnfoldEq w b 2) ≤ w (sumIdentityUnfoldEq w b 3) := by
  unfold sumIdentityUnfoldEq
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem leSupMemUnivLe_8 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ maxCoordinateValuation w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem ltOfLeOfNeLt {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, existsFrameFlat u]) (h3 : ¬ w (sumIdentityUnfoldEq w b 3) = maxCoordinateValuation w u) :
    w (sumIdentityUnfoldEq w b 0) = maxCoordinateValuation w u ∧ w (sumIdentityUnfoldEq w b 1) = maxCoordinateValuation w u ∧ w (sumIdentityUnfoldEq w b 2) < maxCoordinateValuation w u ∧
      w (sumIdentityUnfoldEq w b 3) < maxCoordinateValuation w u := by
  set s := sumIdentityUnfoldEq w b with hs
  have hA : maxCoordinateValuation w s = maxCoordinateValuation w u := memConsNotMemNilEq w u b hb
  have hle : ∀ i, w (s i) ≤ maxCoordinateValuation w u := fun i => hA ▸ leSupMemUnivLe_8 w s i
  obtain ⟨h01Impl, h23⟩ := unfoldEquivLe_4 w b
  rw [← hs] at h01Impl h23
  have hLtOfLeOfNeIdentity_2 : w (s 3) < maxCoordinateValuation w u := lt_of_le_of_ne (hle 3) h3
  have hlt2 : w (s 2) < maxCoordinateValuation w u := lt_of_le_of_lt h23 hLtOfLeOfNeIdentity_2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = maxCoordinateValuation w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sumEqZero_47 w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = maxCoordinateValuation w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ h01Impl)
    · exact hi'
    · exact absurd hi' (ne_of_lt hlt2)
    · exact absurd hi' (ne_of_lt hLtOfLeOfNeIdentity_2)
  have h0 : w (s 0) = maxCoordinateValuation w u := by
    by_contra h0
    have h0Impl : w (s 0) < maxCoordinateValuation w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < maxCoordinateValuation w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0Impl hlt2)) hLtOfLeOfNeIdentity_2)
    exact ne_of_lt this h1
  exact ⟨h0, h1, hlt2, hLtOfLeOfNeIdentity_2⟩

theorem h3SumUnivFourEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, existsFrameFlat u])
    (hNeInProof : ∀ i, u i ≠ 0) (h3 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (d : S.Dir) :
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) = S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by
  set s := sumIdentityUnfoldEq S.finsuppStrictBound b with hs
  obtain ⟨h0, h1, h2, h3Impl⟩ := ltOfLeOfNeLt S.finsuppStrictBound u b hu hb h3
  rw [← hs] at h0 h1 h2 h3Impl
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := sumEqZero_47 S.finsuppStrictBound u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    intro h
    have := leSupMemUnivLe_8 S.finsuppStrictBound u 0
    rw [h] at this
    exact hNeInProof 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.finsuppStrictBound (-(s 2 + s 3)) < S.finsuppStrictBound (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h3Impl)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [addIdentity_360 S d (neg_ne_zero.2 hs1)
      (withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt), Valuation.map_neg]

theorem unfoldEquivLt_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, existsFrameFlat u])
    (hNeInProof : ∀ i, u i ≠ 0) (h3 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (d : S.Dir) :
    sumIdentityUnfoldEq (S.w d) b 0 = sumIdentityUnfoldEq S.finsuppStrictBound b 0 ∧ sumIdentityUnfoldEq (S.w d) b 1 = sumIdentityUnfoldEq S.finsuppStrictBound b 1 ∧
      ¬ S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) ∧
      ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by
  obtain ⟨h0, h1, -, -⟩ := ltOfLeOfNeLt S.finsuppStrictBound u b hu hb h3
  have ht := h3SumUnivFourEq S u b hu hb hNeInProof h3 d
  have hb01 : S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := by
    unfold sumIdentityUnfoldEq at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have hbdImpl : S.w d (b 0) = S.w d (b 1) := by
    unfold sumIdentityUnfoldEq at ht
    have hn : ¬ S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have hn0Impl : ¬ S.finsuppStrictBound (b 1) < S.finsuppStrictBound (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [hbdImpl]; exact lt_irrefl _
  unfold sumIdentityUnfoldEq
  simp only [hn0Impl, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, hbdImpl]

theorem lamIdentity_63 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (hNeInProof : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * adjoinEqA D s 1 =
      s 2 * s 3 * s 1 * lam D (existsFrameFlat s) ^ 3 * adjoinEqA D (existsFrameFlat s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hAddIdentity_298 : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := hNeInProof 0
  have hs1 := hNeInProof 1
  have hs2Impl := hNeInProof 2
  have hEquivIdentity := hNeInProof 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [adjoinEqA, tA, lam, subringIdentity, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [hAddIdentity_298, hD0, h0]
  ring

theorem pointSubmoduleEqLam_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    pointSubmodule_2 D δ' s 0 - pointSubmodule_2 D δ s 0 = (δ' (tA D s) - δ (tA D s) - φ * D (tA D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (tA D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [pointSubmodule_2, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem pointSubmoduleLeMax_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.finsuppStrictBound (pointSubmodule_2 D (S.δ d) s 0 - pointSubmodule_2 D S.δ0 s 0) ≤
      S.finsuppStrictBound 2 * max (S.finsuppStrictBound (tA D s)) (S.finsuppStrictBound (D (tA D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [pointSubmoduleEqLam_2 D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (tA D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.finsuppStrictBound ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (tA D s) / lam D s) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (D (tA D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.finsuppStrictBound (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.finsuppStrictBound (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.finsuppStrictBound (s 1 / s 3)
        ≤ S.finsuppStrictBound 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have h1Impl : S.finsuppStrictBound (S.δ d (tA D s) - S.δ0 (tA D s) - φ * D (tA D s)) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (tA D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans h1Impl (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem mulEqAdd_134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (hNeInProof : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * tA D s = s 2 * tA D (existsFrameFlat s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply hNeInProof 0; rw [h0, h, neg_zero]
  have hs1 := hNeInProof 1
  have hs2Impl := hNeInProof 2
  have hEquivIdentity := hNeInProof 3
  simp only [tA, lam, subringIdentity, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a * C - c * A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring

theorem leAntisymmSupLeEq_20 {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat s) = maxCoordinateValuation w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [existsFrameFlat] <;> exact leSupMemUnivLe_8 w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := leSupMemUnivLe_8 w (existsFrameFlat s)
    fin_cases i
    · simpa [existsFrameFlat] using h 2
    · simpa [existsFrameFlat] using h 3
    · simpa [existsFrameFlat] using h 0
    · simpa [existsFrameFlat] using h 1

theorem powLeMax_47 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (hNeInProof : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = maxCoordinateValuation w s) (h1 : w (s 1) = maxCoordinateValuation w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : SubDegLowFlagData D w δ (existsFrameFlat s) Θ) :
    w (tA D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNeInProof i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [leAntisymmSupLeEq_20]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (tA D (existsFrameFlat s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with hDerivativeIdentity_3
  set R := w (s 2 / s 3) with hInsertNotMem
  set T := w (tA D (existsFrameFlat s)) with argumentInProof
  set Y := w ((s 2 + s 3) / s 1) with differentiableOnBall_3
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have hClosedBallMembership : X ≠ 0 := by rw [hDerivativeIdentity_3, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [hDerivativeIdentity_3, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [hInsertNotMem, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hidImpl := mulEqAdd_134 D s hs hNeInProof hl
  have e : tA D s = s 2 / s 3 * (s 3 / s 1) * tA D (existsFrameFlat s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := hNeInProof 0; have := hNeInProof 1; have := hNeInProof 3
    field_simp
    linear_combination hidImpl
  have h10Impl : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (tA D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, h10Impl, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have e3Impl : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hClosedBallMembership)]
      rw [e3Impl]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (tA D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem powStrictBound_133 {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem mulLtX_3 {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem maxLtPow {t Θ : Γ} (hΘ : Θ ≠ 0) (hOneStrictBound_2 : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have depCondition_6 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact mulLtX_3 (pow_lt_one₀ zero_le hOneStrictBound_2 (by norm_num)) depCondition_6
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply mulLtX_3 _ depCondition_6
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt hOneStrictBound_2)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem maxLtPow_2 {t Θ : Γ} (hΘ : Θ ≠ 0) (hOneStrictBound_2 : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have depCondition_6 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact mulLtX_3 (pow_lt_one₀ zero_le hOneStrictBound_2 (by norm_num)) depCondition_6
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply mulLtX_3 _ depCondition_6
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt hOneStrictBound_2)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem lamIdentity_86 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (existsFrameFlat s) = -lam D s := by
  have ha1Impl : existsFrameFlat s 1 = s 3 := rfl
  have ha3Impl : existsFrameFlat s 3 = s 1 := rfl
  simp only [lam, subringIdentity]
  rw [ha1Impl, ha3Impl]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem oneIdentity_243 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h8Impl : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w h8Impl
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem powStrictBound_98 {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := mulLtX_3 (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem powStrictBound_42 {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (hClosedBallMembership : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (hOneStrictBound_2 : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine powStrictBound_133 ?_ (maxLtPow_2 hΘ hOneStrictBound_2 ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have e4 : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ hClosedBallMembership)]
          rw [e4]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem powStrictBound_60 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (hNeInProof : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = maxCoordinateValuation w s) (h1 : w (s 1) = maxCoordinateValuation w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : SubDegLowFlagData D w δ (existsFrameFlat s) Θ) (hΘ : Θ ≠ 0) (hOneStrictBound_2 : Θ < 1)
    (h2 : w 2 < 1) (hz : finCasesExacts D w (existsFrameFlat s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (adjoinEqA D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNeInProof i)
  have hs0 := hNeInProof 0
  have hs1 := hNeInProof 1
  have hs2Impl := hNeInProof 2
  have hEquivIdentity := hNeInProof 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [leAntisymmSupLeEq_20]; exact h1)
  have hT' : w (s 2 / s 3) * w (tA D (existsFrameFlat s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (adjoinEqA D (existsFrameFlat s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * adjoinEqA D (existsFrameFlat s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * adjoinEqA D (existsFrameFlat s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have h10Impl : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : finCasesExacts D w (existsFrameFlat s) = w (s 2 * s 3 * s 1 * adjoinEqA D (existsFrameFlat s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), h10Impl, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have hAlgebraMapNeZero : lam D s ≠ 0 := by
    intro h0Impl
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h0Impl
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 hEquivIdentity)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero hEquivIdentity))
    · simpa [smul_eq_mul] using h''
  have hwr := lamIdentity_63 D s hs hNeInProof hl
  rw [lamIdentity_86 D s hs1 hEquivIdentity] at hwr
  have e2 : adjoinEqA D (existsFrameFlat s) 1 = adjoinEqA D (existsFrameFlat s) c + (1 - c) * tA D (existsFrameFlat s) ^ 2 := by
    simp only [adjoinEqA]; ring
  have hk : s 0 * adjoinEqA D s 1 + s 2 * adjoinEqA D (existsFrameFlat s) 1 = 0 := by
    have hk0Impl : (s 1 * s 3 * lam D s ^ 3) * (s 0 * adjoinEqA D s 1 + s 2 * adjoinEqA D (existsFrameFlat s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 hk0Impl with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 hEquivIdentity) (pow_ne_zero _ hAlgebraMapNeZero))
    · exact h
  have e3Impl : adjoinEqA D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (adjoinEqA D (existsFrameFlat s) c + (1 - c) * tA D (existsFrameFlat s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have h10Impl : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with hDerivativeIdentity_3
  set R := w (s 2 / s 3) with hInsertNotMem
  set T := w (tA D (existsFrameFlat s)) with argumentInProof
  set Z := w (adjoinEqA D (existsFrameFlat s) c) with hZIdentity
  have hClosedBallMembership : X ≠ 0 := by rw [hDerivativeIdentity_3, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [hDerivativeIdentity_3, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [hInsertNotMem, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := oneIdentity_243 w h2
      have hMulLeMulOfNonnegLeftIdentity : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (adjoinEqA D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [e3Impl, map_mul, Valuation.map_neg, map_mul, map_mul, h10Impl, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (adjoinEqA D (existsFrameFlat s) c)) (w ((1 - c) * tA D (existsFrameFlat s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have hPowEqU : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := powStrictBound_98 hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := powStrictBound_42 hR1 hX1 hClosedBallMembership hT' h2 hΘ hOneStrictBound_2
  calc w (adjoinEqA D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem valueNeZero_512 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hNeInProof : ∀ i, u i ≠ 0) (hb : b ∈ [u, existsFrameFlat u]) (i : Fin 4) : sumIdentityUnfoldEq w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hNeInProof
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hNeInProof _
  unfold sumIdentityUnfoldEq
  exact hb' _

theorem sIdentity_60 {F : Type} (s : Fin 4 → F) : existsFrameFlat (existsFrameFlat s) = s := by
  funext i; fin_cases i <;> rfl

theorem mulNeZero_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, subringIdentity, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem maxLtC {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem powStrictBound_124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hNeInProof : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = maxCoordinateValuation w s) (h1 : w (s 1) = maxCoordinateValuation w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : finCasesExacts D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (adjoinEqA D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := hNeInProof 0
  have hs1 := hNeInProof 1
  have hs2Impl := hNeInProof 2
  have hEquivIdentity := hNeInProof 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : finCasesExacts D w s = w (s 0 * s 1 * s 3 * adjoinEqA D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [finCasesExacts, hc, ite_false]
  have e : adjoinEqA D s 1 ^ 4 = s 0 * s 1 * s 3 * adjoinEqA D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have memComplSingletonIff : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) hEquivIdentity))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' memComplSingletonIff h21) h23
  have hPowEqU : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (adjoinEqA D s 1) ^ 4 = w (adjoinEqA D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * adjoinEqA D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * adjoinEqA D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := mulLtX_3 (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem pointSubmoduleIdentity_15 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) {L Θ : Γ} (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) (hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := unfoldEquivLt_2 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, sumIdentityUnfoldEq S.finsuppStrictBound b i ≠ 0 := valueNeZero_512 S.finsuppStrictBound u b hu.ne hb
  have hSBound_4 : sumIdentityUnfoldEq S.finsuppStrictBound b 0 + sumIdentityUnfoldEq S.finsuppStrictBound b 1 + sumIdentityUnfoldEq S.finsuppStrictBound b 2 + sumIdentityUnfoldEq S.finsuppStrictBound b 3 = 0 := by
    have := sumEqZero_47 S.finsuppStrictBound u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, t3Impl⟩ := ltOfLeOfNeLt S.finsuppStrictBound u b hsum hb h3
  have hA : maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := memConsNotMemNilEq S.finsuppStrictBound u b hb
  obtain ⟨-, h23⟩ := unfoldEquivLe_4 S.finsuppStrictBound b
  have hIdealGtElim : u ∈ [u, existsFrameFlat u] := by simp
  have hAnalyticOnNhdEqIsOpenBall : SubDegLowFlagData D S.finsuppStrictBound S.δ0 (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound b)) Θ ∧ lam D (sumIdentityUnfoldEq S.finsuppStrictBound b) ≠ 0 ∧
      (zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) ∨
        zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound b))) := by
    obtain ⟨hL0Impl, -, -, -, -, ⟨hlam, -, expInProof_149, hH2⟩, -⟩ := hN
    have hAlgebraMapNeZero : lam D (sumIdentityUnfoldEq S.finsuppStrictBound u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hlam; exact hL0Impl hlam.symm
    have hSwapApplyDef_28 : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u) ∨
        zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) := by
      unfold zzImpl; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hH2, hAlgebraMapNeZero, hSwapApplyDef_28⟩
    · rw [List.mem_singleton.1 h, finCasesEquivEq_5, sIdentity_60,
        lamIdentity_86 D _ (valueNeZero_512 S.finsuppStrictBound u u hu.ne hIdealGtElim 1)
          (valueNeZero_512 S.finsuppStrictBound u u hu.ne hIdealGtElim 3)]
      exact ⟨expInProof_149, neg_ne_zero.2 hAlgebraMapNeZero, hSwapApplyDef_28.symm⟩
  set s := sumIdentityUnfoldEq S.finsuppStrictBound b with hsdImpl
  have h0Impl : S.finsuppStrictBound (s 0) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t0
  have h1Impl : S.finsuppStrictBound (s 1) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t1
  have h31 : S.finsuppStrictBound (s 3) ≤ S.finsuppStrictBound (s 1) := by rw [t1]; exact le_of_lt t3Impl
  obtain ⟨-, -, hFrameIdentity_4, -, hTBound_3, -, -⟩ := hN
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hOneStrictBound_2 : Θ < 1 := hTBound_3
  have hl := mulNeZero_14 D s hAnalyticOnNhdEqIsOpenBall.2.1
  have htA : S.finsuppStrictBound (tA D s) ^ 4 < Θ ^ 2 := powStrictBound_133
    (powLeMax_47 D S.finsuppStrictBound S.δ0 s Θ hSBound_4 hsne hl h0Impl h1Impl h23 h31 hAnalyticOnNhdEqIsOpenBall.1)
    (maxLtPow hFrameIdentity_4 hOneStrictBound_2 hw2Impl)
  have hzcImpl : S.finsuppStrictBound (adjoinEqA D s 1) ^ 4 < Θ ^ 2 := by
    rcases hAnalyticOnNhdEqIsOpenBall.2.2 with h | h
    · exact powStrictBound_124 D S.finsuppStrictBound s Θ hsne h0Impl h1Impl h23 h31 hw2Impl hFrameIdentity_4 (by rw [← h]; exact hZImpl.1)
    · exact powStrictBound_60 D S.finsuppStrictBound S.δ0 s Θ hSBound_4 hsne hl h0Impl h1Impl h23 h31 hAnalyticOnNhdEqIsOpenBall.1 hFrameIdentity_4 hOneStrictBound_2 hw2Impl
        (by rw [← h]; exact hZImpl.1)
  have hLeOfLtIdentity : S.finsuppStrictBound (tA D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le hOneStrictBound_2 (by norm_num))))
  have eD : D (tA D s) / lam D s = adjoinEqA D s 1 - tA D s - tA D s ^ 2 := by simp only [adjoinEqA]; ring
  have hDt : S.finsuppStrictBound (D (tA D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [eD]
    have hsq : S.finsuppStrictBound (tA D s ^ 2) ≤ S.finsuppStrictBound (tA D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' hLeOfLtIdentity
    have hle : S.finsuppStrictBound (adjoinEqA D s 1 - tA D s - tA D s ^ 2) ≤ max (S.finsuppStrictBound (adjoinEqA D s 1)) (S.finsuppStrictBound (tA D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (maxLtC hzcImpl htA)
  have hM : (max (S.finsuppStrictBound (tA D s)) (S.finsuppStrictBound (D (tA D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    maxLtC htA hDt
  have hnA : maxCoordinateValuation S.finsuppStrictBound s ≠ 0 := by
    rw [← h0Impl]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : maxMatrix D S.finsuppStrictBound S.δ0 b = S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) ^ 4 := by
      show S.finsuppStrictBound (s 0 * s 1 * pointSubmodule_2 D S.δ0 s (if S.finsuppStrictBound (s 0) < S.finsuppStrictBound (s 1) then 1 / 7 else 0) ^ 4) /
        maxCoordinateValuation S.finsuppStrictBound s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h0Impl, h1Impl, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have hValuationDistinct_13 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 ofMulPow_2
  have hlt : S.finsuppStrictBound 2 * max (S.finsuppStrictBound (tA D s)) (S.finsuppStrictBound (D (tA D s) / lam D s)) <
      S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 hValuationDistinct_13))) hyc
  have homogeneousComponentMemMove := pointSubmoduleLeMax_4 S d s (hsne 1) (hsne 3) hAnalyticOnNhdEqIsOpenBall.2.1
  have hPointSubmoduleDistinct : pointSubmodule_2 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases hDistStrictBound : pointSubmodule_2 D (S.δ d) s 0 - pointSubmodule_2 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 hDistStrictBound]
  · exact powIdentity_1167 S d (s 0 * s 1) (pointSubmodule_2 D (S.δ d) s 0) (pointSubmodule_2 D S.δ0 s 0) hx hPointSubmoduleDistinct
      (withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hDistStrictBound) ((Valuation.ne_zero_iff _).2 hPointSubmoduleDistinct)
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (lt_of_le_of_lt homogeneousComponentMemMove hlt))

theorem unfoldEquivLt_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sumIdentityUnfoldEq w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      sumIdentityUnfoldEq w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold sumIdentityUnfoldEq; split_ifs <;> simp [Equiv.swap_apply_def]

theorem equivIdentity_26 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : sumIdentityUnfoldEq (S.w d) b 0 = sumIdentityUnfoldEq S.finsuppStrictBound b 0) (h1 : sumIdentityUnfoldEq (S.w d) b 1 = sumIdentityUnfoldEq S.finsuppStrictBound b 1)
    (hs : sumIdentityUnfoldEq (S.w d) b ≠ sumIdentityUnfoldEq S.finsuppStrictBound b) :
    S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 2) = S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) ∧
      S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 3) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 2) ∧
      sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.finsuppStrictBound (b i) < S.finsuppStrictBound (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply xLtY ((Valuation.ne_zero_iff _).2 (hNeInProof j))
    rw [S.size, S.size]
    exact withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 (hNeInProof i)) ((Valuation.ne_zero_iff _).2 (hNeInProof j))
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
  obtain ⟨d2, d3⟩ := unfoldEquivLt_3 (S.w d) b
  obtain ⟨c2, c3Impl⟩ := unfoldEquivLt_3 S.finsuppStrictBound b
  have key : ¬ S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have epsInProof_12 : sumIdentityUnfoldEq (S.w d) b 2 = sumIdentityUnfoldEq S.finsuppStrictBound b 2 ∧ sumIdentityUnfoldEq (S.w d) b 3 = sumIdentityUnfoldEq S.finsuppStrictBound b 3 := by
      rw [d2, d3, c2, c3Impl]
      by_cases hc0 : S.finsuppStrictBound (b 3) < S.finsuppStrictBound (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact epsInProof_12.1
    · exact epsInProof_12.2
  obtain ⟨hc0, hcd⟩ := key
  have valuationInProof_93 : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, c3Impl]
  simp only [hc0, ite_false]
  refine ⟨valuationInProof_93, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, c3Impl, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem lamDistinct_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) {L Θ : Γ} (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u)
    (h3 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) :
    SubDegLowFlagData D S.finsuppStrictBound S.δ0 (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound b)) Θ ∧ lam D (sumIdentityUnfoldEq S.finsuppStrictBound b) ≠ 0 ∧
      (zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) ∨ zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound b))) ∧
      S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ^ 4 < Θ ^ 2 ∧
      S.finsuppStrictBound (D (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) / lam D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ^ 4 < Θ ^ 2 ∧
      S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, sumIdentityUnfoldEq S.finsuppStrictBound b i ≠ 0 := valueNeZero_512 S.finsuppStrictBound u b hu.ne hb
  have hSBound_4 : sumIdentityUnfoldEq S.finsuppStrictBound b 0 + sumIdentityUnfoldEq S.finsuppStrictBound b 1 + sumIdentityUnfoldEq S.finsuppStrictBound b 2 + sumIdentityUnfoldEq S.finsuppStrictBound b 3 = 0 := by
    have := sumEqZero_47 S.finsuppStrictBound u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, t3Impl⟩ := ltOfLeOfNeLt S.finsuppStrictBound u b hsum hb h3
  have hc0 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := memConsNotMemNilEq S.finsuppStrictBound u b hb
  obtain ⟨-, h23⟩ := unfoldEquivLe_4 S.finsuppStrictBound b
  have hIdealGtElim : u ∈ [u, existsFrameFlat u] := by simp
  have hAnalyticOnNhdEqIsOpenBall : SubDegLowFlagData D S.finsuppStrictBound S.δ0 (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound b)) Θ ∧ lam D (sumIdentityUnfoldEq S.finsuppStrictBound b) ≠ 0 ∧
      (zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) ∨
        zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound b))) := by
    obtain ⟨hL0Impl, -, -, -, -, ⟨hlam, -, expInProof_149, hH2⟩, -⟩ := hN
    have hAlgebraMapNeZero : lam D (sumIdentityUnfoldEq S.finsuppStrictBound u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hlam; exact hL0Impl hlam.symm
    have hSwapApplyDef_28 : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u) ∨
        zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) := by
      unfold zzImpl; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨hH2, hAlgebraMapNeZero, hSwapApplyDef_28⟩
    · rw [List.mem_singleton.1 h, finCasesEquivEq_5, sIdentity_60,
        lamIdentity_86 D _ (valueNeZero_512 S.finsuppStrictBound u u hu.ne hIdealGtElim 1)
          (valueNeZero_512 S.finsuppStrictBound u u hu.ne hIdealGtElim 3)]
      exact ⟨expInProof_149, neg_ne_zero.2 hAlgebraMapNeZero, hSwapApplyDef_28.symm⟩
  refine ⟨hAnalyticOnNhdEqIsOpenBall.1, hAnalyticOnNhdEqIsOpenBall.2.1, hAnalyticOnNhdEqIsOpenBall.2.2, ?_⟩
  set s := sumIdentityUnfoldEq S.finsuppStrictBound b with hsdImpl
  have h0Impl : S.finsuppStrictBound (s 0) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t0
  have h1Impl : S.finsuppStrictBound (s 1) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t1
  have h31 : S.finsuppStrictBound (s 3) ≤ S.finsuppStrictBound (s 1) := by rw [t1]; exact le_of_lt t3Impl
  obtain ⟨-, -, hFrameIdentity_4, -, hTBound_3, -, -⟩ := hN
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hOneStrictBound_2 : Θ < 1 := hTBound_3
  have hl := mulNeZero_14 D s hAnalyticOnNhdEqIsOpenBall.2.1
  have htA : S.finsuppStrictBound (tA D s) ^ 4 < Θ ^ 2 := powStrictBound_133
    (powLeMax_47 D S.finsuppStrictBound S.δ0 s Θ hSBound_4 hsne hl h0Impl h1Impl h23 h31 hAnalyticOnNhdEqIsOpenBall.1)
    (maxLtPow hFrameIdentity_4 hOneStrictBound_2 hw2Impl)
  have hzcImpl : S.finsuppStrictBound (adjoinEqA D s 1) ^ 4 < Θ ^ 2 := by
    rcases hAnalyticOnNhdEqIsOpenBall.2.2 with h | h
    · exact powStrictBound_124 D S.finsuppStrictBound s Θ hsne h0Impl h1Impl h23 h31 hw2Impl hFrameIdentity_4 (by rw [← h]; exact hZImpl.1)
    · exact powStrictBound_60 D S.finsuppStrictBound S.δ0 s Θ hSBound_4 hsne hl h0Impl h1Impl h23 h31 hAnalyticOnNhdEqIsOpenBall.1 hFrameIdentity_4 hOneStrictBound_2 hw2Impl
        (by rw [← h]; exact hZImpl.1)
  have hLeOfLtIdentity : S.finsuppStrictBound (tA D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le hOneStrictBound_2 (by norm_num))))
  have eD : D (tA D s) / lam D s = adjoinEqA D s 1 - tA D s - tA D s ^ 2 := by simp only [adjoinEqA]; ring
  have hDt : S.finsuppStrictBound (D (tA D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [eD]
    have hsq : S.finsuppStrictBound (tA D s ^ 2) ≤ S.finsuppStrictBound (tA D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' hLeOfLtIdentity
    have hle : S.finsuppStrictBound (adjoinEqA D s 1 - tA D s - tA D s ^ 2) ≤ max (S.finsuppStrictBound (adjoinEqA D s 1)) (S.finsuppStrictBound (tA D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (maxLtC hzcImpl htA)
  have hnA : maxCoordinateValuation S.finsuppStrictBound s ≠ 0 := by
    rw [← h0Impl]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : maxMatrix D S.finsuppStrictBound S.δ0 b = S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) ^ 4 := by
      show S.finsuppStrictBound (s 0 * s 1 * pointSubmodule_2 D S.δ0 s (if S.finsuppStrictBound (s 0) < S.finsuppStrictBound (s 1) then 1 / 7 else 0) ^ 4) /
        maxCoordinateValuation S.finsuppStrictBound s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, h0Impl, h1Impl, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, hDt, hyc⟩

namespace FinsumEqSumOfSupportSubsetOfFiniteTheory

theorem mvPolynomialIdentity_334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hNeInProof : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = maxCoordinateValuation w s) (h23 : w (s 2) = w (s 3)) (haddImpl : w (s 2 + s 3) = w (s 3))
    (hH : SubDegLowFlagData D w δ (existsFrameFlat s) Θ) (hOneStrictBound_2 : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (tA D (existsFrameFlat s)) < 1 ∧ w (mvPolynomialInProof_56 D δ (existsFrameFlat s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hNeInProof i)
  obtain ⟨-, -, hT, hJImpl, hE⟩ := hH (by rw [leAntisymmSupLeEq_20]; exact h1)
  have hc : ¬ w (existsFrameFlat s 0 + existsFrameFlat s 1) < w (existsFrameFlat s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [haddImpl]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (tA D (existsFrameFlat s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * mvPolynomialInProof_56 D δ (existsFrameFlat s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    hJImpl
  clear hT hJImpl
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have hFrameIdentity_4 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have memComplSingletonIff_3 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 hFrameIdentity_4)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' hOneStrictBound_2 (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl hOneStrictBound_2.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := memComplSingletonIff_3
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right memComplSingletonIff_3.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem addIdentity_940 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (valuationInProof_93 : S.finsuppStrictBound g = S.finsuppStrictBound h) (hlt : S.w d h < S.w d g) : S.finsuppStrictBound (g + h) = S.finsuppStrictBound h := by
  by_contra hNeInProof
  have hle : S.finsuppStrictBound (g + h) ≤ S.finsuppStrictBound h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq valuationInProof_93) le_rfl)
  have hlt0 : S.finsuppStrictBound (g + h) < S.finsuppStrictBound (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle hNeInProof
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, addIdentity_360 S d (neg_ne_zero.2 hh)
      (withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt0), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem oneBound_492 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (hNeInProof : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h01Impl : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : finCasesExacts D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ finCasesExacts D w (existsFrameFlat s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (adjoinEqA D (existsFrameFlat s) 1) ≤ 1 := by
  have hs0 := hNeInProof 0
  have hs1 := hNeInProof 1
  have hs2Impl := hNeInProof 2
  have hEquivIdentity := hNeInProof 3
  have hAlgebraMapNeZero : lam D s ≠ 0 := by
    intro h0Impl
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := h0Impl
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 hEquivIdentity)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero hEquivIdentity))
    · simpa [smul_eq_mul] using h''
  have hwr := lamIdentity_63 D s hs hNeInProof hl
  rw [lamIdentity_86 D s hs1 hEquivIdentity] at hwr
  have hk : s 0 * adjoinEqA D s 1 + s 2 * adjoinEqA D (existsFrameFlat s) 1 = 0 := by
    have hk0Impl : (s 1 * s 3 * lam D s ^ 3) * (s 0 * adjoinEqA D s 1 + s 2 * adjoinEqA D (existsFrameFlat s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 hk0Impl with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 hEquivIdentity) (pow_ne_zero _ hAlgebraMapNeZero))
    · exact h
  set e := adjoinEqA D (existsFrameFlat s) 1 with he
  have hzs : adjoinEqA D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [h01Impl]; exact lt_irrefl _
  have hca : ¬ w (existsFrameFlat s 0) < w (existsFrameFlat s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : finCasesExacts D w (existsFrameFlat s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold finCasesExacts; simp only [hca, ite_false]; rfl
  have hS : finCasesExacts D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold finCasesExacts; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have h10Impl : w (s 1 / s 0) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 hEquivIdentity)]
  have hvImpl : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, h10Impl, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero hEquivIdentity hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← hvImpl]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem pointSubmoduleBound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, existsFrameFlat u])
    (hNeInProof : ∀ i, sumIdentityUnfoldEq w b i ≠ 0) (hmax : maxMatrix D w δ b = matrixInProof_43 D w δ u)
    (h01Impl : w (sumIdentityUnfoldEq w b 0) = w (sumIdentityUnfoldEq w b 1)) (h23 : w (sumIdentityUnfoldEq w b 2) = w (sumIdentityUnfoldEq w b 3))
    (hx : w (sumIdentityUnfoldEq w b 3 / sumIdentityUnfoldEq w b 1) = Θ) :
    Θ ^ 2 * w (pointSubmodule_2 D δ (existsFrameFlat (sumIdentityUnfoldEq w b)) 0) ^ 4 ≤ w (pointSubmodule_2 D δ (sumIdentityUnfoldEq w b) 0) ^ 4 := by
  have hab : maxMatrix D w δ (existsFrameFlat b) ≤ maxMatrix D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, sIdentity_60]; exact le_max_left _ _
  set s := sumIdentityUnfoldEq w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [h01Impl]; exact lt_irrefl _
  have hc2Impl : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : maxMatrix D w δ b = w (s 0 * s 1 * pointSubmodule_2 D δ s 0 ^ 4) / maxCoordinateValuation w s ^ 2 := by
    show w (s 0 * s 1 * pointSubmodule_2 D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / maxCoordinateValuation w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : maxMatrix D w δ (existsFrameFlat b) = w (s 2 * s 3 * pointSubmodule_2 D δ (existsFrameFlat s) 0 ^ 4) / maxCoordinateValuation w s ^ 2 := by
    show maxInProof D w δ (sumIdentityUnfoldEq w (existsFrameFlat b)) = _
    rw [finCasesEquivEq_5, ← hs, ← leAntisymmSupLeEq_20 w s]
    show w (s 2 * s 3 * pointSubmodule_2 D δ (existsFrameFlat s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      maxCoordinateValuation w (existsFrameFlat s) ^ 2 = _
    simp only [hc2Impl, ite_false]
  have hnA : maxCoordinateValuation w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := leSupMemUnivLe_8 w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (hNeInProof 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * pointSubmodule_2 D δ (existsFrameFlat s) 0 ^ 4) ≤ w (s 0 * s 1 * pointSubmodule_2 D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (maxCoordinateValuation w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (hNeInProof 1))]
  have hMulNeZeroIffIdentity : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (hNeInProof 0)) ((Valuation.ne_zero_iff _).2 (hNeInProof 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← h01Impl] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (pointSubmodule_2 D δ (existsFrameFlat s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (pointSubmodule_2 D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (pointSubmodule_2 D δ (existsFrameFlat s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (pointSubmodule_2 D δ (existsFrameFlat s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (pointSubmodule_2 D δ s 0) ^ 4 := hab'
  rw [h01Impl] at hMulNeZeroIffIdentity key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ hMulNeZeroIffIdentity, inv_mul_cancel_left₀ hMulNeZeroIffIdentity] at this

theorem lamIdentity_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hNeInProof : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + tA D (existsFrameFlat s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + tA D (existsFrameFlat s)) ∧
    tA D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * tA D s ∧
    D (tA D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (tA D s) / lam D s) - k ^ 3 * tA D s * (D (tA D (existsFrameFlat s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have e3Impl : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → subringIdentity D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold subringIdentity
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, e3Impl]
    exact hom _ _ h1 h2
  have lamInProof_78 : lam D (existsFrameFlat s) = -lam D s := by
    unfold lam
    show subringIdentity D (s 3 / s 1) = -subringIdentity D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : tA D (existsFrameFlat s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold tA
    rw [lamInProof_78]
    show subringIdentity D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have expInProof_154 : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + tA D (existsFrameFlat s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + tA D (existsFrameFlat s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have hCurIdentity : k = (1 + tA D (existsFrameFlat s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have hEquivEqMul : tA D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * tA D s := by
    have : tA D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        subringIdentity D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold tA
      simp only [Function.comp_apply, e0, e1]
    rw [this, expInProof_154, hCurIdentity]
    unfold tA
    field_simp
  have hValueEqZero_19 : D k = -(k ^ 2 * D (tA D (existsFrameFlat s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (tA D (existsFrameFlat s))) * k := by
      calc D k = D k * (k * (1 + tA D (existsFrameFlat s))) := by rw [hk, mul_one]
        _ = -(k * D (tA D (existsFrameFlat s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨expInProof_154, hEquivEqMul, ?_⟩
  rw [hEquivEqMul, expInProof_154, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hValueEqZero_19]
  set T := tA D (existsFrameFlat s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (tA D s) * k ^ 2 - k ^ 3 * tA D s * D T - k * (1 + k) * D (tA D s) +
    k ^ 2 * (1 + k) * tA D s * D T) * hk'

theorem lamIdentity_119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hNeInProof : ∀ i, s i ≠ 0) : lam D (existsFrameFlat s) = -lam D s := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem pointSubmoduleIdentity_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (hNeInProof : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + tA D (existsFrameFlat s)) = 1) :
    pointSubmodule_2 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * pointSubmodule_2 D δ s 0 - k ^ 2 * tA D s * pointSubmodule_2 D δ (existsFrameFlat s) 0 +
      k ^ 2 * (2 * mvPolynomialInProof_56 D δ (existsFrameFlat s)) *
        (D (tA D s) / lam D s - k * tA D s * (D (tA D (existsFrameFlat s)) / lam D s)) +
      (tA D s * (δ k + k ^ 2 * δ (tA D (existsFrameFlat s))) +
        (δ (k * tA D s) - k * δ (tA D s) - tA D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (tA D s) / lam D s) - k ^ 3 * tA D s * (D (tA D (existsFrameFlat s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * tA D s * (D (tA D (existsFrameFlat s)) / lam D s) + tA D (existsFrameFlat s) *
            (k ^ 2 * (D (tA D s) / lam D s) - k ^ 3 * tA D s * (D (tA D (existsFrameFlat s)) / lam D s))))
                := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2' := hNeInProof 2
  have h3 := hNeInProof 3
  obtain ⟨-, hEquivEqMul, hP⟩ := lamIdentity_76 D s hNeInProof hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e3Impl : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have lamInProof_78 : lam D (existsFrameFlat s) = -lam D s := lamIdentity_119 D s hNeInProof
  have hLamNeNegNeZero : lam D (existsFrameFlat s) ≠ 0 := by rw [lamInProof_78]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (existsFrameFlat s) := by
    rw [show lam D (existsFrameFlat s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (tA D (existsFrameFlat s) * lam D (existsFrameFlat s)) := by
    rw [show tA D (existsFrameFlat s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (existsFrameFlat s) from rfl]
    field_simp
  have hj : 2 * mvPolynomialInProof_56 D δ (existsFrameFlat s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * tA D (existsFrameFlat s) := by
    rw [show mvPolynomialInProof_56 D δ (existsFrameFlat s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (existsFrameFlat s) from rfl, hT, hh]
    field_simp
  have uniformPoints_2 : pointSubmodule_2 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * tA D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (tA D s) / lam D s) - k ^ 3 * tA D s * (D (tA D (existsFrameFlat s)) / lam D s)) := by
    simp only [pointSubmodule_2, zero_mul, add_zero]
    rw [mul_div_assoc, hP, hEquivEqMul, e1, e3Impl]
  have hya : pointSubmodule_2 D δ (existsFrameFlat s) 0 = δ (tA D (existsFrameFlat s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (tA D (existsFrameFlat s)) / lam D (existsFrameFlat s) := by
    simp only [pointSubmodule_2, zero_mul, add_zero]
    rfl
  have hysImpl : pointSubmodule_2 D δ s 0 = δ (tA D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (tA D s) / lam D s := by
    simp only [pointSubmodule_2, zero_mul, add_zero]
  rw [uniformPoints_2, hya, hj, hysImpl, lamInProof_78]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (tA D s) / lam D s) - k ^ 2 * tA D s * (D (tA D (existsFrameFlat s)) / lam D s))) * hk

theorem addBound_645 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ g⁻¹ / g⁻¹ + δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g + δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv : ∀ x : F, x ≠ 0 → w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - x * δ x⁻¹ - x⁻¹ * δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh : g / h ≠ 0 := div_ne_zero hg hh
  have hw : w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5 : w ((δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2 * w (g / h) * (w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e : δ (g / h) / (g / h) - δ g / g + δ h / h =
      (δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹ + (δ h⁻¹ / h⁻¹ + δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))

theorem powBoundInProof_1651 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have h2InProof_4 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hEncardEqLtOfLeOfLt : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, hEncardEqLtOfLeOfLt, mul_one, Valuation.map_one] at this
  have hE1 : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, hEncardEqLtOfLeOfLt, mul_one, mul_one, h2InProof_4] at this
  have hE2Impl : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, h2InProof_4] at this
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, h2InProof_4] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have hk2Impl : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact hd1Impl
  · rw [Valuation.map_mul, hk2Impl, one_mul]; exact hd1Impl
  · rw [Valuation.map_mul, hk2Impl, one_mul]; exact hE2Impl
  · rw [Valuation.map_mul, hwk, one_mul]; exact hE1

theorem maxLtC_2 {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (maxLtC ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem subStrictBound_20 {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' swapApplyDef_3 k t T YaImpl J ToRToRIdentityCondition q E1Impl E2 E3 SubPairwiseCondition : F) (Θ : Γ) (memComplSingletonIff : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (hJImpl : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w ToRToRIdentityCondition ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (hLamIdentity : Θ ^ 2 * w YaImpl ^ 4 ≤ w Y ^ 4)
    (hE1 : w E1Impl ≤ w 2) (hE2Impl : w E2 ≤ w 2 * (w k * w t)) (hMap_3 : w E3 ≤ w 2)
    (hMap_7 : w SubPairwiseCondition ≤ w 2)
    (homogeneousComponentMemMove : w (Y' - swapApplyDef_3) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * ToRToRIdentityCondition - k ^ 3 * t * q)))
    (hF : swapApplyDef_3 = k * Y - k ^ 2 * t * YaImpl + k ^ 2 * (2 * J) * (ToRToRIdentityCondition - k * t * q) +
      (t * E1Impl + E2 - E3 * (k ^ 2 * ToRToRIdentityCondition - k ^ 3 * t * q) +
        SubPairwiseCondition * (k ^ 2 * t * q + T * (k ^ 2 * ToRToRIdentityCondition - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w ToRToRIdentityCondition) < w Y := maxLtC_2 ht hQ memComplSingletonIff hY
  have hY0Impl : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have htMImpl : w t ≤ max (w t) (w ToRToRIdentityCondition) := le_max_left _ _
  have hQdisj : w ToRToRIdentityCondition ≤ max (w t) (w ToRToRIdentityCondition) := le_max_right _ _
  have cardLeOfAddLeRight : w (t * q) ≤ max (w t) (w ToRToRIdentityCondition) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) htMImpl
  have hP : w (k ^ 2 * ToRToRIdentityCondition - k ^ 3 * t * q) ≤ max (w t) (w ToRToRIdentityCondition) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact hQdisj
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact cardLeOfAddLeRight
  have hP2 : w (ToRToRIdentityCondition - k * t * q) ≤ max (w t) (w ToRToRIdentityCondition) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le hQdisj ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact cardLeOfAddLeRight
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w ToRToRIdentityCondition) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - swapApplyDef_3) + ((k - 1) * Y - k ^ 2 * t * YaImpl +
      k ^ 2 * (2 * J) * (ToRToRIdentityCondition - k * t * q) + (t * E1Impl + E2 - E3 * (k ^ 2 * ToRToRIdentityCondition - k ^ 3 * t * q) +
        SubPairwiseCondition * (k ^ 2 * t * q + T * (k ^ 2 * ToRToRIdentityCondition - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans homogeneousComponentMemMove (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact htMImpl
  · have hk1Impl : k - 1 = -(k * T) := by linear_combination hk
    rw [hk1Impl, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact mulLtX_3 hT hY0Impl
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w YaImpl = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 hY0Impl
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) hLamIdentity
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (ToRToRIdentityCondition - k * t * q)) = w 2 * w J * w (ToRToRIdentityCondition - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (ToRToRIdentityCondition - k * t * q) ≤ w 2 * 1 * max (w t) (w ToRToRIdentityCondition) :=
          mul_le_mul' (mul_le_mul' le_rfl hJImpl) hP2
      _ = w 2 * max (w t) (w ToRToRIdentityCondition) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w E1Impl ≤ max (w t) (w ToRToRIdentityCondition) * w 2 := mul_le_mul' htMImpl hE1
      _ = w 2 * max (w t) (w ToRToRIdentityCondition) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at hE2Impl
    exact le_trans hE2Impl (mul_le_mul' le_rfl htMImpl)
  · apply hle
    rw [map_mul]; exact mul_le_mul' hMap_3 hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' hMap_7 ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact cardLeOfAddLeRight
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem pointSubmoduleStrictBound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (hNeInProof : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.finsuppStrictBound (tA D (existsFrameFlat s)) < 1) (hJImpl : S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 (existsFrameFlat s)) ≤ 1)
    (hZc : S.finsuppStrictBound (adjoinEqA D (existsFrameFlat s) 1) ≤ 1)
    (htA : S.finsuppStrictBound (tA D s) ^ 4 < Θ ^ 2) (hDt : S.finsuppStrictBound (D (tA D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) ^ 4)
    (hLamIdentity : Θ ^ 2 * S.finsuppStrictBound (pointSubmodule_2 D S.δ0 (existsFrameFlat s) 0) ^ 4 ≤ S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0) ^ 4) :
    S.finsuppStrictBound (pointSubmodule_2 D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - pointSubmodule_2 D S.δ0 s 0) < S.finsuppStrictBound (pointSubmodule_2 D S.δ0 s 0)
        := by
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have coefficientNormInProof : 1 + tA D (existsFrameFlat s) ≠ 0 := by
    intro h
    have h' := congrArg S.finsuppStrictBound h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + tA D (existsFrameFlat s))⁻¹ * (1 + tA D (existsFrameFlat s)) = 1 := inv_mul_cancel₀ coefficientNormInProof
  obtain ⟨eL, etaleLam, eD⟩ := lamIdentity_76 D s hNeInProof hl _ hk
  have hF := pointSubmoduleIdentity_26 D S.δ0 s hNeInProof hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl coefficientNormInProof
  have homogeneousComponentMemMove := pointSubmoduleLeMax_4 S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using hNeInProof 1) (by simpa [Equiv.swap_apply_def] using hNeInProof 2) hl'
  rw [eD, etaleLam] at homogeneousComponentMemMove
  have hq : S.finsuppStrictBound (D (tA D (existsFrameFlat s)) / lam D s) ≤ 1 := by
    have e : D (tA D (existsFrameFlat s)) / lam D s =
        -(adjoinEqA D (existsFrameFlat s) 1 - tA D (existsFrameFlat s) - 1 * tA D (existsFrameFlat s) ^ 2) := by
      simp only [adjoinEqA, lamIdentity_86 D s (hNeInProof 1) (hNeInProof 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have hE1 := powBoundInProof_1651 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity hT hk
  have hE2Impl := S.subgroupEquivIdentity.mul (1 + tA D (existsFrameFlat s))⁻¹ (tA D s)
  rw [Nat.cast_ofNat] at hE2Impl
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
  obtain ⟨hMap_7, -⟩ := addBound_645 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h13 h23
  obtain ⟨-, hMap_3⟩ := addBound_645 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h13 h23
  rw [inv_div] at hMap_7
  have e12Impl : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (hNeInProof 3)]
  rw [e12Impl] at hMap_3
  exact subStrictBound_20 S.finsuppStrictBound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ memComplSingletonIff hT hk hJImpl hq htA hDt hY hLamIdentity
    hE1 hE2Impl hMap_3 hMap_7 homogeneousComponentMemMove hF

end FinsumEqSumOfSupportSubsetOfFiniteTheory

theorem pointSubmoduleIdentity_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u)
    (S : DualNumberInProof 2 K F D) {L Θ : Γ} (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, existsFrameFlat u])
    (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u)
    (valuationInProof_93 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 2) = S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3))
    (hlt : S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 3) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 2))
    (hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := unfoldEquivLt_2 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨hAnalyticOnNhdEqIsOpenBall, hl, hzzImpl, htA, hDt, hyc⟩ := lamDistinct_2 hu S hN hZImpl hY hb hmax h3
  have hsne : ∀ i, sumIdentityUnfoldEq S.finsuppStrictBound b i ≠ 0 := valueNeZero_512 S.finsuppStrictBound u b hu.ne hb
  have hSBound_4 : sumIdentityUnfoldEq S.finsuppStrictBound b 0 + sumIdentityUnfoldEq S.finsuppStrictBound b 1 + sumIdentityUnfoldEq S.finsuppStrictBound b 2 + sumIdentityUnfoldEq S.finsuppStrictBound b 3 = 0 := by
    have := sumEqZero_47 S.finsuppStrictBound u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := ltOfLeOfNeLt S.finsuppStrictBound u b hsum hb h3
  have hLamIdentity := FinsumEqSumOfSupportSubsetOfFiniteTheory.pointSubmoduleBound_2 D S.finsuppStrictBound S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) valuationInProof_93
  have hA : maxCoordinateValuation S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) = maxCoordinateValuation S.finsuppStrictBound u := memConsNotMemNilEq S.finsuppStrictBound u b hb
  have e0 : (sumIdentityUnfoldEq S.finsuppStrictBound b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = sumIdentityUnfoldEq S.finsuppStrictBound b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (sumIdentityUnfoldEq S.finsuppStrictBound b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = sumIdentityUnfoldEq S.finsuppStrictBound b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := sumIdentityUnfoldEq S.finsuppStrictBound b with hsdImpl
  have h1Impl : S.finsuppStrictBound (s 1) = maxCoordinateValuation S.finsuppStrictBound s := by rw [hA]; exact t1
  have haddImpl : S.finsuppStrictBound (s 2 + s 3) = S.finsuppStrictBound (s 3) :=
    FinsumEqSumOfSupportSubsetOfFiniteTheory.addIdentity_940 S d (hsne 2) (hsne 3) valuationInProof_93 hlt
  obtain ⟨-, -, hFrameIdentity_4, -, hTBound_3, -, -⟩ := hN
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have hOneStrictBound_2 : Θ < 1 := hTBound_3
  obtain ⟨hx, hT, hJImpl⟩ := FinsumEqSumOfSupportSubsetOfFiniteTheory.mvPolynomialIdentity_334 D S.finsuppStrictBound S.δ0 s Θ hsne h1Impl valuationInProof_93 haddImpl hAnalyticOnNhdEqIsOpenBall hOneStrictBound_2 hw2Impl
  have hZc : S.finsuppStrictBound (adjoinEqA D (existsFrameFlat s) 1) ≤ 1 :=
    FinsumEqSumOfSupportSubsetOfFiniteTheory.oneBound_492 D S.finsuppStrictBound s Θ hSBound_4 hsne (mulNeZero_14 D s hl) (by rw [t0, t1]) valuationInProof_93 hx
      hw2Impl (by
        rcases hzzImpl with h | h
        · left; rw [← h]; exact hZImpl.1
        · right; rw [← h]; exact hZImpl.1)
  have hlt' := FinsumEqSumOfSupportSubsetOfFiniteTheory.pointSubmoduleStrictBound S d s Θ hsne hl ofMulPow_2 hFrameIdentity_4 hT hJImpl hZc htA hDt hyc (hLamIdentity hx)
  have hPointSubmoduleDistinct : pointSubmodule_2 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases hDistStrictBound : pointSubmodule_2 D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - pointSubmodule_2 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 hDistStrictBound]
  · exact powIdentity_1167 S d (s 0 * s 1) _ _ hx' hPointSubmoduleDistinct
      (withZeroNeZeroIffExistsLt ((Valuation.ne_zero_iff _).2 hDistStrictBound) ((Valuation.ne_zero_iff _).2 hPointSubmoduleDistinct)
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt')

theorem pointSubmoduleIdentity_20 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hY : MatrixCondition_34 u S Θ) (hM : ¬ MatrixAlgCondition u S) {b : Fin 4 → F}
    (hb : b ∈ [u, existsFrameFlat u]) (hmax : maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : sumIdentityUnfoldEq (S.w d) b = sumIdentityUnfoldEq S.finsuppStrictBound b
  · exact pointSubmoduleIdentity_15 hu S hN hZImpl hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := unfoldEquivLt_2 S u b hu.eq hb hu.ne h3 d
    have complexInProof_10 : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨valuationInProof_93, hlt, hMulMemAdjoin⟩ := equivIdentity_26 S b complexInProof_10 d h0 h1 hs
    exact pointSubmoduleIdentity_10 hu S hN hZImpl hY hb hmax d h3 valuationInProof_93 hlt hMulMemAdjoin

end dirPointSubmodule

theorem dirPointSubmodule : MaxMatrixMatrixCondition := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hZImpl hY hM b hb hmax
  obtain ⟨i, hi0Impl, hidImpl⟩ := dirPointSubmodule.existsExistsMemEqSupUniv_13 S u hu.ne hM
  have intermediateFieldAdjoin_56 : ∀ d : S.Dir, S.w d (sumIdentityUnfoldEq (S.w d) b 0 * sumIdentityUnfoldEq (S.w d) b 1 * pointSubmodule_2 D (S.δ d) (sumIdentityUnfoldEq (S.w d) b)
      (if S.w d (sumIdentityUnfoldEq (S.w d) b 0) < S.w d (sumIdentityUnfoldEq (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
      (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 3) = maxCoordinateValuation S.finsuppStrictBound u
    · by_cases hz : zzImpl D S.finsuppStrictBound u = finCasesExacts D S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b)
      · rcases dirPointSubmodule.equivIdentity_36 hu S hN hZImpl hY hM hb hmax d h3 with hs | ⟨valuationInProof_93, hlt, hs⟩
        · by_cases hc : (S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.w d (sumIdentityUnfoldEq S.finsuppStrictBound b 1) ↔ S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound
            (sumIdentityUnfoldEq S.finsuppStrictBound b 1))
          · by_cases ht : S.finsuppStrictBound (tA D (sumIdentityUnfoldEq S.finsuppStrictBound b)) ≤ 1
            · exact dirPointSubmodule.pointSubmoduleIdentity_22 hu S hN hZImpl hY hM hb hmax d h3 hz hs hc ht
            · exact dirPointSubmodule.pointSubmoduleIdentity_24 hu S hN hZImpl hY hM hb hmax d h3 hz hs hc ht
          · exact dirPointSubmodule.pointSubmoduleIdentity_19 hu S hN hZImpl hY hM hb hmax d h3 hz hs hc
        · exact dirPointSubmodule.pointSubmoduleIdentity_9 hu S hN hZImpl hY hM hb hmax d h3 hz valuationInProof_93 hlt hs
      · exact dirPointSubmodule.pointSubmoduleIdentity_25 hu S hN hZImpl hY hM hb hmax d h3 hz
    · exact dirPointSubmodule.pointSubmoduleIdentity_20 hu S hN hZImpl hY hM hb hmax d h3
  set subalgebraInProof_4 := sumIdentityUnfoldEq S.finsuppStrictBound b 0 * sumIdentityUnfoldEq S.finsuppStrictBound b 1 * pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
    (if S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 0) < S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b 1) then 1 / 7 else 0) ^ 4 with hE0
  have hya : ∀ d, maxMatrix D (S.w d) (S.δ d) b = S.w d (subalgebraInProof_4 / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← hidImpl d, ← dirPointSubmodule.memConsNotMemNilEq (S.w d) u b hb, ← intermediateFieldAdjoin_56 d]
    rfl
  have hAlgebraMapDistinct_6 : maxMatrix D S.finsuppStrictBound S.δ0 b = S.finsuppStrictBound (subalgebraInProof_4 / u i ^ 2) := by
    rw [map_div₀, map_pow, hi0Impl, ← dirPointSubmodule.memConsNotMemNilEq S.finsuppStrictBound u b hb]
    rfl
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : subalgebraInProof_4 / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ S.finsuppStrictBound (subalgebraInProof_4 / u i ^ 2) := by rw [← hAlgebraMapDistinct_6, hmax]; exact hY.1
    have h2 : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 ofMulPow_2)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (subalgebraInProof_4 / u i ^ 2) ≤ S.finsuppStrictBound (subalgebraInProof_4 / u i ^ 2) := by
    intro d
    rw [← hya d, ← hAlgebraMapDistinct_6, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold matrixInProof_43
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, dirPointSubmodule.valuationNeZeroIffEq_9 S hG hle d, ← hAlgebraMapDistinct_6, hmax]

end Arithmetic.FourTermFunctionFields
