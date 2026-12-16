import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace hcontInProof

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem mulEqAdd_5 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem multiplicativeEqR (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_3 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  simp [primrecSucc, mk]

theorem submoduleEqY (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem lieEqFinrank (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem ackMembershipEqExp : (1 : Γ) = mk 0 0 := rfl

theorem valueEqZero_604 : logLeNatAbs (1 : Γ) = 0 := by rw [ackMembershipEqExp, multiplicativeEqR]

theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [mulEqAdd_5]; simp only [multiplicativeEqR]

theorem subEqCard_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_604]
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem logBound_227 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [lieEqFinrank] at h; simp only [multiplicativeEqR]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem primrecSuccBound {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : logLeNatAbs a = logLeNatAbs b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [lieEqFinrank] at h; simp only [multiplicativeEqR, primrecSuccIdentity_3] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem xLtY {a b : Γ} (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  simp only [multiplicativeEqR] at h
  refine not_le.mp fun h' => ?_
  rw [lieEqFinrank] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem valueNeg {a : Γ} (ha : a ≠ 0) (h : a < 1) (subgroupZMod_3 : primrecSucc a = 0) : logLeNatAbs a < 0 := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  simp only [multiplicativeEqR]; simp only [primrecSuccIdentity_3] at subgroupZMod_3
  have hk : k = 0 := by omega
  subst hk
  rw [ackMembershipEqExp] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [lieEqFinrank] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem equivSumComp {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem algebraMapMapOfNatLt {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) : S.finsuppStrictBound 2 < 1 ∧ logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, valueNeg ((Valuation.ne_zero_iff _).mpr hNeInProof) h0 (S.hPrimrecSuccEqZero 2)⟩

theorem oneStrictBound_13 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply xLtY one_ne_zero
  rw [S.size, valueEqZero_604]; exact (algebraMapMapOfNatLt S).2

theorem powEqMul_26 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [ackMembershipEqExp]
  | succ n ih => rw [pow_succ, ih, mulEqAdd_5]; congr 1 <;> push_cast <;> ring

theorem primrecSuccIdentity_2 (a : Γ) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, ackMembershipEqExp, primrecSuccIdentity_3]; simp [primrecSucc]
    · rw [zero_pow hn.ne']; simp [primrecSucc]
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  rw [powEqMul_26, primrecSuccIdentity_3, primrecSuccIdentity_3]; ring

theorem primrecSuccIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DualNumberInProof 2 K F D) (X : F) (hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0)
    (hClosedBallMembership : S.finsuppStrictBound X = dEqAdd D S.finsuppStrictBound S.δ0 u)
    (hcont : ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ dEqAdd D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, primrecSucc (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at hClosedBallMembership; exact hR0Impl hClosedBallMembership.symm
  have hDerivativeIdentity_3 : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have hslImpl : ∀ d, valuationIdentity_5 u S d ≤ primrecSucc (S.w d X) := by
    intro d
    have hInsertNotMem : dEqAdd D (S.w d) (S.δ d) u ≠ 0 := fun h => hDerivativeIdentity_3 d (le_zero_iff.mp (h ▸ hdom d))
    exact primrecSuccBound (hDerivativeIdentity_3 d) hInsertNotMem (hdom d) (by rw [S.size, hClosedBallMembership, hcont])
  refine ⟨⟨fun d => primrecSucc (S.w d X), S.fin X, hslImpl, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ primrecSucc (S.w d X) := fun d => (hfl d) ▸ hslImpl d
  by_contra hNeInProof
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using hNeInProof
  exact hNeInProof ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem eqOrNeMapZeroLt_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : DualNumberInProof p K F D) (d : S.Dir) (g h : F) (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.finsuppStrictBound g))
  have hNatDegreeEqPolynomial : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr hNatDegreeEqPolynomial
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    obtain ⟨x, k, hx⟩ := submoduleEqY _ hg0
    obtain ⟨y, j, hy⟩ := submoduleEqY _ listHeightLog
    have hk := S.hPrimrecSuccEqZero g
    have hj := S.hPrimrecSuccEqZero h
    rw [hx, primrecSuccIdentity_3] at hk
    rw [hy, primrecSuccIdentity_3] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, multiplicativeEqR, multiplicativeEqR]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((lieEqFinrank y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply xLtY hNatDegreeEqPolynomial
  rw [S.size, S.size]; exact hlt

theorem notLeMulLeMulLeftLt {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem aLtB_6 {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem valueNeZero_520 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) :
    maxCoordinateValuation w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem maxNonnegativeNonnegative_2 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) :
    ∀ d, dEqAdd D (S.w d) (S.δ d) u = maxNonnegative_2 D (S.w d) (S.δ d) u ∧ pairedWronskianRatio D (S.w d) u < maxWronskianRatio D (S.w d) u ∧
      (CondSuccCondition D S.finsuppStrictBound u → CondSuccCondition D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2)
  have hValueNeZero_27 : Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 := hc
  have homogeneousComponentMemMove : ∀ i j, Arithmetic.LevelSeven.pp D S.finsuppStrictBound u i j < Arithmetic.LevelSeven.pp D S.finsuppStrictBound u c.1 c.2 →
      Arithmetic.LevelSeven.pp D (S.w d) u i j < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
    intro i j h
    unfold Arithmetic.LevelSeven.pp at h
    have h1 := eqOrNeMapZeroLt_2 S d _ _ (aLtB_6 h)
    have h2 : Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2 ≤ Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold Arithmetic.LevelSeven.pp
    exact notLeMulLeMulLeftLt (pow_ne_zero _ (valueNeZero_520 hu _)) h1
  have hSymbol_6 : Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) u < Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) u := by
    have h0 := hnn
    unfold Arithmetic.LevelSeven.pairedWronskianRatio at h0 ⊢
    rw [hValueNeZero_27, max_lt_iff] at h0
    exact max_lt (homogeneousComponentMemMove 0 1 h0.1) (homogeneousComponentMemMove 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (oneStrictBound_13 S d) (S.ap d) (hF d)).2.2 hSymbol_6,
    hSymbol_6, fun hN => ⟨hSymbol_6, eqOrNeMapZeroLt_2 S d _ _ hN.2.1, eqOrNeMapZeroLt_2 S d _ _ hN.2.2⟩⟩

theorem maxStrictBound_3 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hN : ¬ CondSuccCondition D S.finsuppStrictBound u) :
    max (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) < maxCoordinateValuation S.finsuppStrictBound u ∨ max (S.finsuppStrictBound (u 2)) (S.finsuppStrictBound (u 3)) < maxCoordinateValuation S.finsuppStrictBound u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.finsuppStrictBound S.δ0 q0 (algebraMapMapOfNatLt S).1 S.subgroupEquivIdentity hF0 hlowImpl hnn
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound u < 1 := (hT.2.1 hN).1
  have hA : 0 < maxCoordinateValuation S.finsuppStrictBound u := by
    have h0 : 0 < S.finsuppStrictBound (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ 0))
  unfold smallerPairValuationRatio at hscImpl
  rw [div_lt_one₀ hA] at hscImpl
  exact min_lt_iff.mp hscImpl

theorem invEqOfMulEqOneRightEq_2 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mulEqAdd_5, ackMembershipEqExp]; congr 1 <;> ring

theorem primrecSuccEqZero_72 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [primrecSucc]
  rcases eq_or_ne b 0 with rfl | hb0Impl
  · simp [primrecSucc]
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha0
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb0Impl
  rw [primrecSuccIdentity_3] at ha hb; rw [mulEqAdd_5, primrecSuccIdentity_3]; omega

theorem primrecSuccEqZero_48 {a : Γ} (ha : primrecSucc a = 0) : primrecSucc a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [primrecSucc]
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha0
  rw [primrecSuccIdentity_3] at ha; rw [invEqOfMulEqOneRightEq_2, primrecSuccIdentity_3]; omega

theorem primrecSuccEqZero_141 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact primrecSuccEqZero_72 ha (primrecSuccEqZero_48 hb)

theorem primrecSuccEqZero_125 {a : Γ} (ha : primrecSucc a = 0) (n : ℕ) : primrecSucc (a ^ n) = 0 := by
  rw [primrecSuccIdentity_2, ha, mul_zero]

theorem primrecSuccEqZero_78 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_106 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_53 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => primrecSucc a = 0) ?_ ?_ hf
  · show primrecSucc ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [primrecSucc]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem hcontEq {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  rw [invEqOfMulEqOneRightEq_2, multiplicativeEqR, multiplicativeEqR]

theorem subIdentity_205 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  rw [div_eq_mul_inv, mulBoundInProof_5 ha (inv_ne_zero hb), hcontEq hb]; ring

theorem replaceNotLtLt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : primrecSucc a = primrecSucc b)
    (h : a < b) : logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  rw [primrecSuccIdentity_3, primrecSuccIdentity_3] at ho; simp only [multiplicativeEqR]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((lieEqFinrank _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem powIdentity_996 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (hN : CondSuccCondition D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (maxCoordinateValuation w u = w (u 1) ∨ maxCoordinateValuation w u = w (u 3)) ∧
      w (u 1) ≤ maxCoordinateValuation w u ∧ w (u 3) ≤ maxCoordinateValuation w u ∧ smallerPairValuationRatio w u = w (u 1) * w (u 3) / maxCoordinateValuation w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : maxCoordinateValuation w u = w (u 1) ∨ maxCoordinateValuation w u = w (u 3) := by
    unfold maxCoordinateValuation; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have hPowBound_74 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h10Impl : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have expLeNorm := hle 3
  unfold smallerPairValuationRatio; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 expLeNorm
  · rw [min_eq_right expLeNorm, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ h10Impl]
  · rw [min_eq_left l1, mul_div_mul_right _ _ hPowBound_74]

theorem powBoundInProof_1640 {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / maxCoordinateValuation w u ^ 2 ≤ smallerPairValuationRatio w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (maxCoordinateValuation w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < maxCoordinateValuation w u := zero_lt_iff.mpr h0
  unfold smallerPairValuationRatio
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / maxCoordinateValuation w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / maxCoordinateValuation w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / maxCoordinateValuation w u * (w (u 3) / maxCoordinateValuation w u) ≤ w (u 1) / maxCoordinateValuation w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / maxCoordinateValuation w u * (w (u 3) / maxCoordinateValuation w u) ≤ w (u 3) / maxCoordinateValuation w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem powIdentity_1127 {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem subLeMax_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (nonnegativeMaxNonnegative D δ' u - nonnegativeMaxNonnegative D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, hNatDegreeEqPolynomial⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := hNatDegreeEqPolynomial ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, nonnegativeMaxNonnegative D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [nonnegativeMaxNonnegative, jjImpl, symbol]; rw [← hgd, ← hNatDegreeEqPolynomial, hcd]; ring
  have key : nonnegativeMaxNonnegative D δ' u - nonnegativeMaxNonnegative D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * subringIdentity D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * subringIdentity D g := by
    rw [e1, e1]; unfold subringIdentity; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← hNatDegreeEqPolynomial, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem subringIdentityStrictBound_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ : F → F)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hN : CondSuccCondition D w u)
    (hT : (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8 ≠ 0)
    (hjs : maxNonnegative D w δ u < smallerPairValuationRatio w u * maxWronskianRatio D w u)
    (hR : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8)
    (ht1Impl : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 <
      (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3)) < w (nonnegativeMaxNonnegative D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D ((u 0 + u 1) / u 3)) < w (nonnegativeMaxNonnegative D δ u) := by
  obtain ⟨e0, e2, hA, hAddEqAddMem, hLtOfLeOfLtIdentity_5, hscImpl⟩ := powIdentity_996 u hu w hN
  have hb1 := hN.2.1
  have coeffInProof_53 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have reflInProof_9 : maxCoordinateValuation w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have hMulNeNeZeroPow : smallerPairValuationRatio w u * maxWronskianRatio D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have hScNeZero : smallerPairValuationRatio w u ≠ 0 := left_ne_zero_of_mul hMulNeNeZeroPow
  have hValueNeZero_27 : maxWronskianRatio D w u ≠ 0 := right_ne_zero_of_mul hMulNeNeZeroPow
  have hMaxNonnegativeNeNeZeroPow : maxNonnegative D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have hMaxNonnegativeIdentity : maxNonnegative D w δ u = w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7) * maxCoordinateValuation w u ^ 3 := by
    simp only [Arithmetic.LevelSeven.maxNonnegative, hN, ↓reduceIte]
  have hJImpl : w (nonnegativeMaxNonnegative D δ u) ≠ 0 := by
    intro h0; apply hMaxNonnegativeNeNeZeroPow; rw [hMaxNonnegativeIdentity, map_mul, map_pow, h0]; simp
  have hprodImpl : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have rankBound_2 : logLeNatAbs (smallerPairValuationRatio w u) = logLeNatAbs (w (u 1)) + logLeNatAbs (w (u 3)) - 2 * logLeNatAbs (maxCoordinateValuation w u) := by
    rw [hscImpl, subIdentity_205 (mul_ne_zero hx hy) (pow_ne_zero _ reflInProof_9), mulBoundInProof_5 hx hy,
      subEqCard_2 reflInProof_9]; push_cast; ring
  have hMaxNonnegativeEqAdd : logLeNatAbs (maxNonnegative D w δ u) = 2 * logLeNatAbs (w (u 1)) + 2 * logLeNatAbs (w (u 3)) +
      7 * logLeNatAbs (w (nonnegativeMaxNonnegative D δ u)) + 3 * logLeNatAbs (maxCoordinateValuation w u) := by
    rw [hMaxNonnegativeIdentity, map_mul, hprodImpl, map_pow,
      mulBoundInProof_5 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hJImpl))
        (pow_ne_zero _ reflInProof_9),
      mulBoundInProof_5 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ hJImpl),
      mulBoundInProof_5 (pow_ne_zero _ hx) (pow_ne_zero _ hy), subEqCard_2 hx, subEqCard_2 hy, subEqCard_2 hJImpl, subEqCard_2 reflInProof_9]
    push_cast; ring
  have locInProof_64 : logLeNatAbs ((smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8) =
      6 * logLeNatAbs (smallerPairValuationRatio w u) + 6 * logLeNatAbs (maxWronskianRatio D w u) + 8 * logLeNatAbs (maxNonnegative D w δ u) := by
    rw [mulBoundInProof_5 (pow_ne_zero _ hMulNeNeZeroPow) (pow_ne_zero _ hMaxNonnegativeNeNeZeroPow), subEqCard_2 hMulNeNeZeroPow, subEqCard_2 hMaxNonnegativeNeNeZeroPow,
      mulBoundInProof_5 hScNeZero hValueNeZero_27]; push_cast; ring
  have hMaxNonnegativeEqBy_4 : logLeNatAbs (maxNonnegative D w δ u) ≤ logLeNatAbs (smallerPairValuationRatio w u) + logLeNatAbs (maxWronskianRatio D w u) := by
    rw [← mulBoundInProof_5 hScNeZero hValueNeZero_27]; exact logBound_227 hMaxNonnegativeNeNeZeroPow hMulNeNeZeroPow hjs.le
  have hLogNonposIdentity : logLeNatAbs (w (u 0 + u 1)) < logLeNatAbs (w (u 1)) :=
    replaceNotLtLt hb hx (by rw [subgroupZMod_3, subgroupZMod_3]) hb1
  have hAddIdentity_264 : logLeNatAbs (w (u 0 + u 1)) < logLeNatAbs (w (u 3)) :=
    replaceNotLtLt hb hy (by rw [subgroupZMod_3, subgroupZMod_3]) coeffInProof_53
  have hlAImpl : logLeNatAbs (maxCoordinateValuation w u) = logLeNatAbs (w (u 1)) ∨ logLeNatAbs (maxCoordinateValuation w u) = logLeNatAbs (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have hLogBoundIdentity_13 : logLeNatAbs (w (u 1)) ≤ logLeNatAbs (maxCoordinateValuation w u) := logBound_227 hx reflInProof_9 hAddEqAddMem
  have hLogBoundIdentity_10 : logLeNatAbs (w (u 3)) ≤ logLeNatAbs (maxCoordinateValuation w u) := logBound_227 hy reflInProof_9 hLtOfLeOfLtIdentity_5
  have subringLeCard : w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3)) < w (nonnegativeMaxNonnegative D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (subringIdentity D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply hJImpl; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ maxWronskianRatio D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hDir : w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have hAddIdentity_328 : logLeNatAbs (pp D w u 1 3) = logLeNatAbs (w (u 1)) + logLeNatAbs (w (u 3)) +
        7 * logLeNatAbs (w (subringIdentity D (u 1 / u 3))) - 2 * logLeNatAbs (maxCoordinateValuation w u) := by
      unfold pp
      rw [subIdentity_205 hDir (pow_ne_zero _ reflInProof_9), map_mul, map_mul, map_pow,
        mulBoundInProof_5 (mul_ne_zero hx hy) (pow_ne_zero _ ho), mulBoundInProof_5 hx hy, subEqCard_2 ho, subEqCard_2 reflInProof_9]
      push_cast; ring
    have l1 := logBound_227 (by unfold pp; exact div_ne_zero hDir (pow_ne_zero _ reflInProof_9)) hValueNeZero_27 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have valueEqZero_22 : logLeNatAbs (w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3))) =
        logLeNatAbs (w (u 0 + u 1)) - logLeNatAbs (w (u 1)) - logLeNatAbs (w (u 3)) + logLeNatAbs (w (subringIdentity D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, mulBoundInProof_5 (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        subIdentity_205 hb (mul_ne_zero hx hy), mulBoundInProof_5 hx hy]; ring
    have l2Impl := logBound_227 hJImpl hM hc
    have ht0Impl : (w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb reflInProof_9)) (pow_ne_zero _ hValueNeZero_27))
        (pow_ne_zero _ hScNeZero)
    have valuationLtOne_10 : logLeNatAbs (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7) =
        7 * (7 * (logLeNatAbs (w (u 0 + u 1)) - logLeNatAbs (maxCoordinateValuation w u)) + 2 * logLeNatAbs (maxWronskianRatio D w u) - 5 * logLeNatAbs (smallerPairValuationRatio w u)) := by
      rw [subEqCard_2 ht0Impl, subIdentity_205 (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb reflInProof_9))
        (pow_ne_zero _ hValueNeZero_27)) (pow_ne_zero _ hScNeZero),
        mulBoundInProof_5 (pow_ne_zero _ (div_ne_zero hb reflInProof_9)) (pow_ne_zero _ hValueNeZero_27),
        subEqCard_2 (div_ne_zero hb reflInProof_9), subEqCard_2 hValueNeZero_27, subEqCard_2 hScNeZero, subIdentity_205 hb reflInProof_9]
      push_cast; ring
    have hlt : (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8 <
        ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 := by
      apply xLtY (pow_ne_zero _ ht0Impl)
      rw [locInProof_64, valuationLtOne_10, hMaxNonnegativeEqAdd, rankBound_2]
      rw [rankBound_2] at hMaxNonnegativeEqBy_4
      rcases hlAImpl with h | h <;> linarith
    exact absurd ht1Impl (not_lt.mpr hlt.le)
  refine ⟨subringLeCard, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have h01Impl := hu.off 0 1 (by decide)
  have isHomogeneousTotalDegree_4 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hMulEqMapMul_5 : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have hPowEqMulPow_2 : (u 0 + u 1) / (u 1 * u 3) * subringIdentity D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold subringIdentity; rw [isHomogeneousTotalDegree_4]; field_simp
  have hSubringIdentityIdentity_53 : (u 0 + u 1) / (u 1 * u 3) * subringIdentity D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold subringIdentity; rw [hMulEqMapMul_5]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← hSubringIdentityIdentity_53] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * subringIdentity D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le subringLeCard (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [hPowEqMulPow_2, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have symbolInProof_8 : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply hJImpl; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have symbolInProof_5 : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply hJImpl; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have hAddNeOff : w (subringIdentity D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold subringIdentity; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have hSubringIdentityEqBy : w (subringIdentity D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold subringIdentity; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have hAlgebraMapAlgebraicClosure : w (u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hAddNeOff, e0, pow_two]
  have hLtOfLeOfLtIdentity_3 : w (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hSubringIdentityEqBy, e2, pow_two]
  have invPosCastPosLt : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / maxCoordinateValuation w u ^ 2 := by
    unfold pp; rw [hAlgebraMapAlgebraicClosure]
  have hNonnegativeEqLeMaxRight : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / maxCoordinateValuation w u ^ 2 := by
    unfold pp; rw [hLtOfLeOfLtIdentity_3]
  have hDir_25 : pp D w u 0 1 ≠ 0 := by
    rw [invPosCastPosLt]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ symbolInProof_5))
      (pow_ne_zero _ reflInProof_9)
  have hDir_20 : pp D w u 2 3 ≠ 0 := by
    rw [hNonnegativeEqLeMaxRight]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ symbolInProof_8))
      (pow_ne_zero _ reflInProof_9)
  have hDir_12 : logLeNatAbs (pp D w u 0 1) =
      2 * logLeNatAbs (w (u 1)) + 7 * logLeNatAbs (w (D (u 0 / u 1))) - 2 * logLeNatAbs (maxCoordinateValuation w u) := by
    rw [invPosCastPosLt, subIdentity_205 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ symbolInProof_5))
      (pow_ne_zero _ reflInProof_9), mulBoundInProof_5 (pow_ne_zero _ hx) (pow_ne_zero _ symbolInProof_5), subEqCard_2 hx,
      subEqCard_2 symbolInProof_5, subEqCard_2 reflInProof_9]; push_cast; ring
  have hDir_18 : logLeNatAbs (pp D w u 2 3) =
      2 * logLeNatAbs (w (u 3)) + 7 * logLeNatAbs (w (D (u 2 / u 3))) - 2 * logLeNatAbs (maxCoordinateValuation w u) := by
    rw [hNonnegativeEqLeMaxRight, subIdentity_205 (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ symbolInProof_8))
      (pow_ne_zero _ reflInProof_9), mulBoundInProof_5 (pow_ne_zero _ hy) (pow_ne_zero _ symbolInProof_8), subEqCard_2 hy,
      subEqCard_2 symbolInProof_8, subEqCard_2 reflInProof_9]; push_cast; ring
  have hNonnegativeEqUnfold : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have hNonnegativeEqUnfold_3 : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have hNonnegativeNeDivNeZero : pairedWronskianRatio D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hDir_25) hNonnegativeEqUnfold)
  have hLogBoundIdentity_12 := logBound_227 hDir_25 hNonnegativeNeDivNeZero hNonnegativeEqUnfold
  have hLogBoundIdentity_7 := logBound_227 hDir_20 hNonnegativeNeDivNeZero hNonnegativeEqUnfold_3
  have lc := logBound_227 hJImpl (div_ne_zero symbolInProof_8 hx) hc
  have hLogBoundIdentity_8 := logBound_227 hJImpl (div_ne_zero symbolInProof_5 hy) hc3
  rw [subIdentity_205 symbolInProof_8 hx] at lc
  rw [subIdentity_205 symbolInProof_5 hy] at hLogBoundIdentity_8
  have hR0Impl : maxWronskianRatio D w u * pairedWronskianRatio D w u ≠ 0 := mul_ne_zero hValueNeZero_27 hNonnegativeNeDivNeZero
  have lR : logLeNatAbs ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7) = 7 * (logLeNatAbs (maxWronskianRatio D w u) + logLeNatAbs (pairedWronskianRatio D w u)) := by
    rw [subEqCard_2 hR0Impl, mulBoundInProof_5 hValueNeZero_27 hNonnegativeNeDivNeZero]; push_cast; ring
  have hPrimrecSuccIdentity_63 : primrecSucc (maxCoordinateValuation w u) = 0 := primrecSuccEqZero_53 _ _ (fun i _ => subgroupZMod_3 _)
  have hPrimrecSuccIdentity_28 : ∀ i j, primrecSucc (pp D w u i j) = 0 := fun i j =>
    primrecSuccEqZero_141 (subgroupZMod_3 _) (primrecSuccEqZero_125 hPrimrecSuccIdentity_63 2)
  have hPrimrecSuccIdentity_45 : primrecSucc (maxWronskianRatio D w u) = 0 := primrecSuccEqZero_53 _ _ (fun c _ => hPrimrecSuccIdentity_28 c.1 c.2)
  have hPrimrecSuccIdentity_24 : primrecSucc (pairedWronskianRatio D w u) = 0 := primrecSuccEqZero_78 (hPrimrecSuccIdentity_28 0 1) (hPrimrecSuccIdentity_28 2 3)
  have hPrimrecSuccIdentity_59 : primrecSucc (smallerPairValuationRatio w u) = 0 := primrecSuccEqZero_141 (primrecSuccEqZero_106
    (primrecSuccEqZero_78 (subgroupZMod_3 _) (subgroupZMod_3 _)) (primrecSuccEqZero_78 (subgroupZMod_3 _) (subgroupZMod_3 _))) hPrimrecSuccIdentity_63
  have hPrimrecSuccIdentity_38 : primrecSucc (maxNonnegative D w δ u) = 0 := by
    rw [hMaxNonnegativeIdentity]; exact primrecSuccEqZero_72 (subgroupZMod_3 _) (primrecSuccEqZero_125 hPrimrecSuccIdentity_63 3)
  have hlt := replaceNotLtLt (pow_ne_zero _ hR0Impl) hT
    (by rw [primrecSuccEqZero_125 (primrecSuccEqZero_72 hPrimrecSuccIdentity_45 hPrimrecSuccIdentity_24),
      primrecSuccEqZero_72 (primrecSuccEqZero_125 (primrecSuccEqZero_72 hPrimrecSuccIdentity_59 hPrimrecSuccIdentity_45) 6)
        (primrecSuccEqZero_125 hPrimrecSuccIdentity_38 8)]) hR
  rw [lR, locInProof_64] at hlt
  rw [rankBound_2] at hMaxNonnegativeEqBy_4
  have hValueIdentity : logLeNatAbs (w (u 1)) + logLeNatAbs (w (u 3)) - 2 * logLeNatAbs (maxCoordinateValuation w u) ≤ 0 := by linarith
  have hjn : logLeNatAbs (maxNonnegative D w δ u) ≤ logLeNatAbs (pairedWronskianRatio D w u) := by
    rw [hMaxNonnegativeEqAdd]; rcases hlAImpl with h | h <;> linarith
  rw [rankBound_2] at hlt
  nlinarith

theorem existsHcont (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hN : CondSuccCondition D S.finsuppStrictBound u) :
    ∃ X : F, S.finsuppStrictBound X = dEqAdd D S.finsuppStrictBound S.δ0 u ∧ ∀ d, S.w d X ≤ dEqAdd D (S.w d) (S.δ d) u := by
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := (algebraMapMapOfNatLt S).1
  obtain ⟨hCardLeR, hjs, hR, ht1Impl⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.finsuppStrictBound S.δ0 q0 hSmallIdentity_2 S.subgroupEquivIdentity hF0 hlowImpl hnn).2.2 hN
  have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := (hL.2.1 K F D u hu S.finsuppStrictBound S.δ0 q0 hSmallIdentity_2 S.subgroupEquivIdentity hF0).1
  rw [hCardLeR] at hR0Impl hR ht1Impl
  obtain ⟨hs1, hs2Impl⟩ := subringIdentityStrictBound_9 u hu S.finsuppStrictBound S.δ0 S.hPrimrecSuccEqZero hN hR0Impl hjs hR ht1Impl
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.finsuppStrictBound u c.1 c.2)
  have hep : maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
  have reflInProof_9 : ∀ w : Valuation F Γ, maxCoordinateValuation w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * subringIdentity D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [hCardLeR]
    obtain ⟨-, -, -, -, -, hscImpl⟩ := powIdentity_996 u hu S.finsuppStrictBound hN
    have hMaxNonnegativeIdentity : maxNonnegative D S.finsuppStrictBound S.δ0 u =
        S.finsuppStrictBound ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7) * maxCoordinateValuation S.finsuppStrictBound u ^ 3 := by
      simp only [Arithmetic.LevelSeven.maxNonnegative, hN, ↓reduceIte]
    rw [hscImpl, hep, hMaxNonnegativeIdentity]
    unfold pp
    rw [powIdentity_1127 (reflInProof_9 _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have hamb := subLeMax_41 u hu S.finsuppStrictBound S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have hlt0 : S.finsuppStrictBound (nonnegativeMaxNonnegative D (S.δ d) u - nonnegativeMaxNonnegative D S.δ0 u) < S.finsuppStrictBound (nonnegativeMaxNonnegative D S.δ0 u) :=
      lt_of_le_of_lt hamb (max_lt hs1 hs2Impl)
    have hJ0Impl : S.finsuppStrictBound (nonnegativeMaxNonnegative D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt0)
    have hDir_21 : S.w d (nonnegativeMaxNonnegative D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp hJ0Impl)
    have hByIdentity_116 : S.w d (nonnegativeMaxNonnegative D (S.δ d) u - nonnegativeMaxNonnegative D S.δ0 u) < S.w d (nonnegativeMaxNonnegative D S.δ0 u) := by
      rcases eq_or_ne (nonnegativeMaxNonnegative D (S.δ d) u - nonnegativeMaxNonnegative D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr hDir_21
      apply xLtY hDir_21
      rw [S.size, S.size]
      exact replaceNotLtLt ((Valuation.ne_zero_iff _).mpr h) hJ0Impl
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt0
    have hJeq : S.w d (nonnegativeMaxNonnegative D (S.δ d) u) = S.w d (nonnegativeMaxNonnegative D S.δ0 u) := by
      have : nonnegativeMaxNonnegative D (S.δ d) u = nonnegativeMaxNonnegative D S.δ0 u + (nonnegativeMaxNonnegative D (S.δ d) u - nonnegativeMaxNonnegative D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ hByIdentity_116]
    obtain ⟨hInsertNotMem, -, hNdImpl⟩ := maxNonnegativeNonnegative_2 hL u hu S q0 q hB hF0 hF hnn d
    have hMaxNonnegativeIdentity : maxNonnegative D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D (S.δ d) u ^ 7) * maxCoordinateValuation (S.w d) u ^ 3 := by
      simp only [Arithmetic.LevelSeven.maxNonnegative, hNdImpl hN, ↓reduceIte]
    rw [hInsertNotMem]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [hMaxNonnegativeIdentity]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * subringIdentity D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / maxCoordinateValuation (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D (S.δ d) u ^ 7) * maxCoordinateValuation (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [powIdentity_1127 (reflInProof_9 _)]
          simp only [map_mul, map_pow, hJeq]
      _ ≤ (smallerPairValuationRatio (S.w d) u * maxWronskianRatio D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D (S.δ d) u ^ 7) * maxCoordinateValuation (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (powBoundInProof_1640 u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem algebraMapIdentity_374 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DualNumberInProof p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := submoduleEqY _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := submoduleEqY _ ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr h)
  have h1 := S.const d c
  have h2 := S.hPrimrecSuccEqZero (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, primrecSuccIdentity_3] at h1
  rw [hy, primrecSuccIdentity_3] at h2
  rw [hx, hy, multiplicativeEqR, multiplicativeEqR] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem addIdentity_1286 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < maxCoordinateValuation v u) (h1 : v (u 1) < maxCoordinateValuation v u) :
    v (u 3) = maxCoordinateValuation v u ∧ v (u 2) = maxCoordinateValuation v u ∧ v (u 0 + u 1) < maxCoordinateValuation v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < maxCoordinateValuation v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < maxCoordinateValuation v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ maxCoordinateValuation v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = maxCoordinateValuation v u := by
    by_contra h3
    have h3Impl : v (u 3) < maxCoordinateValuation v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < maxCoordinateValuation v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' h3Impl)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < maxCoordinateValuation v u := by
      fin_cases k
      exacts [h0, h1, h2', h3Impl]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem maxIdentity_270 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = maxCoordinateValuation v u) (h01Impl : max (v (u 0)) (v (u 1)) < maxCoordinateValuation v u) :
    smallerPairValuationRatio v u = max (v (u 0)) (v (u 1)) / maxCoordinateValuation v u := by
  unfold smallerPairValuationRatio
  rw [min_eq_left (h01Impl.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem subringIdentityEqPow_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (i j : Fin 4)
    (h3 : v (u 3) = maxCoordinateValuation v u) (h01Impl : max (v (u 0)) (v (u 1)) < maxCoordinateValuation v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * subringIdentity D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (smallerPairValuationRatio v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / maxCoordinateValuation v u) ^ 7 * maxWronskianRatio D v u ^ 2 / smallerPairValuationRatio v u ^ 5) ^ 7 =
      (smallerPairValuationRatio v u * maxWronskianRatio D v u) ^ 14 := by
  have hscImpl : smallerPairValuationRatio v u = v (u 0 + u 1) / maxCoordinateValuation v u := by rw [maxIdentity_270 v u h3 h01Impl, hs]
  have hN : maxCoordinateValuation v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / maxCoordinateValuation v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, hscImpl]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (maxCoordinateValuation v u * maxCoordinateValuation v u ^ 2) ^ 14 = maxCoordinateValuation v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [hscImpl]
    have h7 : (v (u 0 + u 1) / maxCoordinateValuation v u) ^ 7 =
        (v (u 0 + u 1) / maxCoordinateValuation v u) ^ 2 * (v (u 0 + u 1) / maxCoordinateValuation v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem addEqMax_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : DualNumberInProof p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1)
    (h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1)) (hgeImpl : S.finsuppStrictBound (u 1) ≤ S.finsuppStrictBound (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have ha1Impl : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.finsuppStrictBound (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.finsuppStrictBound e < S.finsuppStrictBound (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := eqOrNeMapZeroLt_2 S d _ _ he0
  have ha0 : S.finsuppStrictBound a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.finsuppStrictBound (a * u 1) = S.finsuppStrictBound (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq h01Impl.symm), h01Impl]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have hb0Impl : 1 ≤ S.finsuppStrictBound (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.finsuppStrictBound ((a + 1) * u 1) = S.finsuppStrictBound (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le hgeImpl)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact hgeImpl
  have sumBound : S.w d a = 1 := by rw [ha, algebraMapIdentity_374 S d c, ← ha, ha0]
  have hbdImpl : 1 ≤ S.w d (a + 1) := by rw [ha1Impl, algebraMapIdentity_374 S d, ← ha1Impl]; exact hb0Impl
  have symbolInProof_5 : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, sumBound, one_mul]; exact hed),
      map_mul, sumBound, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left hbdImpl _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [symbolInProof_5, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left hbdImpl _)

theorem existsLtOfLeOfLtLeMaxLeft (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hN : ¬ CondSuccCondition D S.finsuppStrictBound u)
    (h12 : max (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) < maxCoordinateValuation S.finsuppStrictBound u)
    (hnb : ¬ (S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) ∧ S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u ∧
      ∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.finsuppStrictBound X = dEqAdd D S.finsuppStrictBound S.δ0 u ∧ ∀ d, S.w d X ≤ dEqAdd D (S.w d) (S.δ d) u := by
  have dirInProof_15 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt (le_max_left _ _) h12
  have hAddEqAddMem : S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := addIdentity_1286 S.finsuppStrictBound u hu.eq dirInProof_15 hAddEqAddMem
  have hAddNeZero_2 : S.finsuppStrictBound (u 0) < S.finsuppStrictBound (u 3) := dirInProof_15.trans_eq h3.symm
  have h13 : S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 3) := hAddEqAddMem.trans_eq h3.symm
  have hgeImpl : S.finsuppStrictBound (u 1) ≤ S.finsuppStrictBound (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.finsuppStrictBound (u 0 + u 1) = max (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) := by
    rcases lt_or_ge (S.finsuppStrictBound (u 1)) (S.finsuppStrictBound (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) hgeImpl
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
  have hep : maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.finsuppStrictBound S.δ0 q0 (algebraMapMapOfNatLt S).1 S.subgroupEquivIdentity hF0 hlowImpl hnn).2.1 hN
  obtain ⟨hv0Impl, -⟩ := subringIdentityEqPow_3 D S.finsuppStrictBound u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * subringIdentity D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [hv0Impl, hT.2, hep]
  have hle3 : S.w d (u 3) ≤ maxCoordinateValuation (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hd0Impl := eqOrNeMapZeroLt_2 S d _ _ hAddNeZero_2
  have hd1Impl := eqOrNeMapZeroLt_2 S d _ _ h13
  obtain ⟨lamInProof_82, -, -⟩ :=
    addIdentity_1286 (S.w d) u hu.eq (hd0Impl.trans_le hle3) (hd1Impl.trans_le hle3)
  have hMaxEqMaxLt_3 : max (S.w d (u 0)) (S.w d (u 1)) < maxCoordinateValuation (S.w d) u := (max_lt hd0Impl hd1Impl).trans_eq lamInProof_82
  have hsdImpl : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.finsuppStrictBound (u 0)) (S.finsuppStrictBound (u 1)) with h | h | h
    · have h' := eqOrNeMapZeroLt_2 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra hNeInProof
        push Not at hNeInProof
        exact hnb ⟨h, dirInProof_15, fun c => not_lt.mpr (hNeInProof c)⟩
      exact addEqMax_8 S d u (hu.ne 1) c0 hc0 h hgeImpl
    · have h' := eqOrNeMapZeroLt_2 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨hValuationPolynomial, ht1Impl⟩ := subringIdentityEqPow_3 D (S.w d) u hu c.1 c.2 lamInProof_82 hMaxEqMaxLt_3 hsdImpl
  obtain ⟨hInsertNotMem, -, -⟩ := maxNonnegativeNonnegative_2 hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ maxWronskianRatio D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [hValuationPolynomial, hInsertNotMem]
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ ht1Impl.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem univIdentity_110 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem univIdentityEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u :=
  univIdentity_110 (fun i => w (u i)) σ

theorem unfoldEqInProof_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [univIdentityEq]; rfl

theorem unfoldUnfoldEqEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  unfold maxWronskianRatio
  simp only [unfoldEqInProof_32]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem nonnegativeIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    pairedWronskianRatio D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pairedWronskianRatio D w u := by
  unfold pairedWronskianRatio
  rw [unfoldEqInProof_32, unfoldEqInProof_32]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have s3Impl : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, s3Impl]
  exact max_comm _ _

theorem equivIff_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) :
    CondSuccCondition D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ CondSuccCondition D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s3Impl : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold CondSuccCondition
  rw [nonnegativeIdentity_14, unfoldUnfoldEqEq_3]
  simp only [Function.comp_apply, s0, s1, s3Impl]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem equivEqNonnegative (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D)
    (q0 : F → F) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) :
    (SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, maxCoordinateValuation w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = maxCoordinateValuation w u ∧
      pairedWronskianRatio D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pairedWronskianRatio D w u ∧ maxWronskianRatio D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = maxWronskianRatio D w u ∧
      (CondSuccCondition D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ CondSuccCondition D w u) := by
  refine ⟨fun hlowImpl => ?_, fun w => ⟨univIdentityEq w u _, nonnegativeIdentity_14 D w u,
    unfoldUnfoldEqEq_3 D w u _, equivIff_2 u hu w⟩⟩
  have hR : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    (hL.2.1 K F D u hu S.finsuppStrictBound S.δ0 q0 (algebraMapMapOfNatLt S).1 S.subgroupEquivIdentity hF0).2.1 _
  unfold SubmoduleCondition at hlowImpl ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact hlowImpl _ E hE

theorem subringIdentityIdentity_198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold subringIdentity
  rw [e]
  field_simp
  ring

theorem subringIdentityIdentity_96 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u)
    (h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1)) (dirInProof_15 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u)
    (hres : ∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ CondSuccCondition D S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∧
      S.finsuppStrictBound (subringIdentity D (u 0 / u 1)) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ∧ maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u 1 3 ∧
      S.finsuppStrictBound ((subringIdentity D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) = dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hNeInProof := hu.ne
  have h2 : S.finsuppStrictBound 2 < 1 := (algebraMapMapOfNatLt S).1
  obtain ⟨coefficientNormInProof, hT2Impl, -⟩ := hL.2.2.2.2.2 K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hF0 hlowImpl hnn
  have hInrMembership : S.finsuppStrictBound (u 0 + u 1) = S.finsuppStrictBound (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [hNeInProof 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.finsuppStrictBound.map_add _ _).trans (by rw [h01Impl, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.finsuppStrictBound (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNeInProof 1)
    calc S.finsuppStrictBound (u 0 + u 1) / S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 1) / S.finsuppStrictBound (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ CondSuccCondition D S.finsuppStrictBound u := fun h => (lt_irrefl _ (hInrMembership ▸ h.2.1))
  obtain ⟨hValueIdentity, hCardLeR⟩ := hT2Impl hN
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (u i))
  have hAddEqAddMem : S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u := h01Impl ▸ dirInProof_15
  have h23 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, hInrMembership]; exact hAddEqAddMem
  have hNoetherian : (Finset.univ.sup fun i => S.finsuppStrictBound (u i)) = maxCoordinateValuation S.finsuppStrictBound u := rfl
  rw [hNoetherian] at hi0Impl
  have hLeAntisymmIdentity_4 : S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi0Impl
    · exact absurd hi0Impl (ne_of_gt dirInProof_15)
    · exact absurd hi0Impl (ne_of_gt hAddEqAddMem)
    · refine ⟨hi0Impl.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.finsuppStrictBound.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← hi0Impl]; exact h23),
        Valuation.map_neg, ← hi0Impl]
    · refine ⟨?_, hi0Impl.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.finsuppStrictBound.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← hi0Impl]; exact h23),
        Valuation.map_neg, ← hi0Impl]
  obtain ⟨hu2, hu3⟩ := hLeAntisymmIdentity_4
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound u = S.finsuppStrictBound (u 1) / maxCoordinateValuation S.finsuppStrictBound u := by
    unfold smallerPairValuationRatio; rw [h01Impl, max_self, hu2, hu3, max_self, min_eq_left hAddEqAddMem.le]
  have hom : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) := fun i j =>
    subringIdentityIdentity_198 D (hNeInProof i) (hNeInProof j)
  have hpp : ∀ i j, pp D S.finsuppStrictBound u i j =
      S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) * S.finsuppStrictBound (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7 / maxCoordinateValuation S.finsuppStrictBound u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.finsuppStrictBound (subringIdentity D (u 0) - subringIdentity D (u 1)) with hx
  set y := S.finsuppStrictBound (subringIdentity D (u 2) - subringIdentity D (u 3)) with hy
  set m := S.finsuppStrictBound (subringIdentity D (u 1) - subringIdentity D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have hL3 : ∀ i, S.finsuppStrictBound (subringIdentity D (u i) - subringIdentity D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : subringIdentity D (u 0) - subringIdentity D (u 3) = (subringIdentity D (u 0) - subringIdentity D (u 1)) + (subringIdentity D (u 1) - subringIdentity D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.finsuppStrictBound.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have hSubringIdentityEqBy_13 : ∀ i j, S.finsuppStrictBound (subringIdentity D (u i) - subringIdentity D (u j)) ≤ Q := by
    intro i j
    have e : subringIdentity D (u i) - subringIdentity D (u j) =
        (subringIdentity D (u i) - subringIdentity D (u 3)) - (subringIdentity D (u j) - subringIdentity D (u 3)) := by ring
    rw [e]; exact S.finsuppStrictBound.map_sub_le (hL3 i) (hL3 j)
  have hPowIdentity_9 : ∀ i j, S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) = S.finsuppStrictBound (u 1) * maxCoordinateValuation S.finsuppStrictBound u →
      pp D S.finsuppStrictBound u i j = smallerPairValuationRatio S.finsuppStrictBound u * S.finsuppStrictBound (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, hscImpl, mul_div_right_comm, sq, mul_div_mul_right _ _ inlInr]
  have hdiag : ∀ i, pp D S.finsuppStrictBound u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.finsuppStrictBound u i j = pp D S.finsuppStrictBound u j i := by
    intro i j; rw [hpp, hpp, S.finsuppStrictBound.map_sub_swap, mul_comm (S.finsuppStrictBound (u i))]
  have hb01 : pp D S.finsuppStrictBound u 0 1 ≤ max (pairedWronskianRatio D S.finsuppStrictBound u) (smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have hnnInProof_2 : pp D S.finsuppStrictBound u 2 3 ≤ max (pairedWronskianRatio D S.finsuppStrictBound u) (smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) = S.finsuppStrictBound (u 1) * maxCoordinateValuation S.finsuppStrictBound u →
      pp D S.finsuppStrictBound u i j ≤ max (pairedWronskianRatio D S.finsuppStrictBound u) (smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7) := by
    intro i j h
    rw [hPowIdentity_9 i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (hSubringIdentityEqBy_13 i j) 7) _)
  have hbound : ∀ i j, pp D S.finsuppStrictBound u i j ≤ max (pairedWronskianRatio D S.finsuppStrictBound u) (smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact hnnInProof_2
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact hnnInProof_2)
      | exact hbc _ _ (by simp only [h01Impl, hu2, hu3, mul_comm])
  have hPowIdentity_208 : maxWronskianRatio D S.finsuppStrictBound u ≤ smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7 := by
    have h' : maxWronskianRatio D S.finsuppStrictBound u ≤ max (pairedWronskianRatio D S.finsuppStrictBound u) (smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have hPowEqMulLeOne : smallerPairValuationRatio S.finsuppStrictBound u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' hValueIdentity.le hValueIdentity.le
  have hKeyIdentity_2 : x ^ 7 < maxWronskianRatio D S.finsuppStrictBound u := by
    by_contra h; rw [not_lt] at h
    have hPowIdentity_757 : pp D S.finsuppStrictBound u 0 1 = smallerPairValuationRatio S.finsuppStrictBound u ^ 2 * x ^ 7 := by
      rw [hx, hpp, h01Impl, hscImpl, div_pow, ← sq, mul_div_right_comm]
    have : smallerPairValuationRatio S.finsuppStrictBound u ^ 2 * maxWronskianRatio D S.finsuppStrictBound u ≤ pairedWronskianRatio D S.finsuppStrictBound u :=
      (mul_le_mul_right h _).trans (hPowIdentity_757 ▸ le_max_left _ _)
    exact absurd coefficientNormInProof (not_lt.mpr this)
  have hPowEqOneLePow_15 : y ^ 7 < maxWronskianRatio D S.finsuppStrictBound u := by
    have hPowIdentity_744 : pp D S.finsuppStrictBound u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 inlInr), one_mul]
    calc y ^ 7 = pp D S.finsuppStrictBound u 2 3 := hPowIdentity_744.symm
      _ ≤ pairedWronskianRatio D S.finsuppStrictBound u := le_max_right _ _
      _ < smallerPairValuationRatio S.finsuppStrictBound u ^ 2 * maxWronskianRatio D S.finsuppStrictBound u := coefficientNormInProof
      _ ≤ maxWronskianRatio D S.finsuppStrictBound u := mul_le_of_le_one_left' hPowEqMulLeOne
  have hPowEqMulLeOfLeOneLeft : smallerPairValuationRatio S.finsuppStrictBound u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' hValueIdentity.le
  have hMaxEqBy_43 : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (hPowIdentity_208.trans (hPowEqMulLeOfLeOneLeft.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr hKeyIdentity_2)
    · exact absurd (hPowIdentity_208.trans (hPowEqMulLeOfLeOneLeft.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr hPowEqOneLePow_15)
  have isMaximalInProof_12 : Q = m := max_eq_left hMaxEqBy_43.le
  have hArithmeticEqSubringIdentity : pp D S.finsuppStrictBound u 1 3 = smallerPairValuationRatio S.finsuppStrictBound u * m ^ 7 := hPowIdentity_9 1 3 (by rw [hu3])
  have hep : maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [hArithmeticEqSubringIdentity, ← isMaximalInProof_12]; exact hPowIdentity_208
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt hMaxEqBy_43
  · rw [hCardLeR, hep, hArithmeticEqSubringIdentity, map_pow, map_mul, map_pow, map_pow, map_div₀, hInrMembership, hu3, ← hscImpl, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem powIdentity_945 (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem powIdentity_575 (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem powBoundInProof_1509 (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (hcrImpl : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' hcrImpl 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := powIdentity_575 o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem subringIdentityIdentity_117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    subringIdentity D (a / c) = subringIdentity D (a / b) + subringIdentity D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold subringIdentity
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem subringIdentityBound_16 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u)
    (h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1)) (dirInProof_15 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u)
    (hres : ∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((subringIdentity D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ dEqAdd D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    subringIdentityIdentity_96 hL u hu S q0 q hB hF0 hF hlowImpl hnn h01Impl dirInProof_15 hres
  rw [(maxNonnegativeNonnegative_2 hL u hu S q0 q hB hF0 hF hnn d).1]
  have hNeInProof := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hAddNeZero_2 : S.w d (u 0) < S.w d (u 3) := eqOrNeMapZeroLt_2 S d _ _ (by rw [h3]; exact dirInProof_15)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    eqOrNeMapZeroLt_2 S d _ _ (by rw [h3, ← h01Impl]; exact dirInProof_15)
  have hAddSubgroupBound : S.w d (u 0) < S.w d (u 2) := eqOrNeMapZeroLt_2 S d _ _ (by rw [h2]; exact dirInProof_15)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    eqOrNeMapZeroLt_2 S d _ _ (by rw [h2, ← h01Impl]; exact dirInProof_15)
  have hOneLeSM : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have hEquivIdentity : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [hOneLeSM]; exact max_lt hAddNeZero_2 h13
  have hs2Impl : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [hOneLeSM]; exact max_lt hAddSubgroupBound h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact hEquivIdentity.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact hs2Impl.ne h'
  have hA : maxCoordinateValuation (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact hAddNeZero_2.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
  have hSubringIdentityIdentity_28 : S.w d (subringIdentity D (u 0 / u 3)) = S.w d (subringIdentity D (u 1 / u 3)) := by
    rw [subringIdentityIdentity_117 D (u 0) (u 1) (u 3) (hNeInProof 0) (hNeInProof 1) (hNeInProof 3)]
    exact (S.w d).map_add_eq_of_lt_right (eqOrNeMapZeroLt_2 S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (subringIdentity D (u i / u 3)) = S.w d (subringIdentity D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [hOneLeSM, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [hOneLeSM, max_eq_left h.le], hSubringIdentityIdentity_28⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (subringIdentity D (u 1 / u 3)) ^ 7 ≤
      maxWronskianRatio D (S.w d) u := by
    obtain ⟨i, hi1, hi2Impl⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ maxWronskianRatio D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← powIdentity_945 _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, hi2Impl, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have hScNeZero : smallerPairValuationRatio (S.w d) u ≠ 0 := by
    unfold smallerPairValuationRatio
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have hscImpl : smallerPairValuationRatio (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold smallerPairValuationRatio
    rw [hA, ← hOneLeSM]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [Arithmetic.LevelSeven.maxNonnegative_2]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact powBoundInProof_1509 _ _ _ _ hScNeZero hep hscImpl

theorem mulStrictBound_35 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem aLtB_8 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem powStrictBound_49 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (mulStrictBound_35 hb h)

theorem invEqOfMulEqOneRightEq_3 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [mulEqAdd_5, ackMembershipEqExp]; congr 1 <;> ring)

theorem negInjPushLt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (subgroupZMod_3 : primrecSucc a = primrecSucc b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := submoduleEqY a ha
  obtain ⟨y, j, rfl⟩ := submoduleEqY b hb
  simp only [primrecSuccIdentity_3, neg_inj] at subgroupZMod_3
  subst subgroupZMod_3
  simp only [multiplicativeEqR]
  by_contra hc
  push Not at hc
  exact absurd ((lieEqFinrank y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem symbolEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : natDegreeIdentity D δ q x y = natDegreeIdentity D δ q y x := by
  simp only [natDegreeIdentity, jjImpl, symbol]; ring

theorem subringIdentityIdentity_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  simp only [subringIdentity, map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_193 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem subringIdentityIdentity_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    jjImpl D δ x y = δ x / (2 * x) * subringIdentity D y - δ y / (2 * y) * subringIdentity D x := by
  simp only [jjImpl, symbol, subringIdentity]; field_simp

theorem valueEqZero_1324 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : IsHomogeneousSubalgebraCondition 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem mulOneOneMulLe_7 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem addNegCancelMapOneLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := valueEqZero_1324 ha
  have h1 := mulOneOneMulLe_7 ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem addBound_762 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (mulOneOneMulLe_7 ha)

theorem mulLeOne_18 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem addEqSubringIdentity_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (fieldRangeInProof_4 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (natDegreeIdentity D δ q (x * z) y - natDegreeIdentity D δ q x y - natDegreeIdentity D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (natDegreeIdentity D δ q (-1) y - subringIdentity D y ^ 2) ≤ w 2 * w (subringIdentity D y) ^ 2 ∧
      w (natDegreeIdentity D δ q y y - subringIdentity D y ^ 2) ≤ w 2 * w (subringIdentity D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * natDegreeIdentity D δ q x (1 + y) - y ^ 2 * natDegreeIdentity D δ q x y -
          y * subringIdentity D x * (subringIdentity D y - subringIdentity D x)) ≤
          w 2 * max (w (jjImpl D δ x (1 + y))) (w (subringIdentity D x)) * w (subringIdentity D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (hh1Impl : w h < 1)
    (dirInProof_14 : w (1 + h) = 1) (hla : subringIdentity D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (subringIdentity D U) < w h * w (subringIdentity D U) ^ 2)
    (hD2Impl : w (D h) ^ 2 < w h * w (subringIdentity D U) ^ 2)
    (hneg : w h * w (jjImpl D δ U (h * -U)) ^ 2 < w (subringIdentity D U) ^ 2) :
    w (natDegreeIdentity D δ q (-U) (U * (1 + h))) = w h * w (subringIdentity D U) ^ 2 := by
  have derivationInProof_133 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hSubringIdentityNeValuation_2 : w (subringIdentity D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have hAddDistinct_19 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at dirInProof_14; exact zero_ne_one dirInProof_14
  have hnU : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hDir_39 : w h ≤ 1 := hh1Impl.le
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hl2Impl : w h * w (subringIdentity D U) ^ 2 ≤ w (subringIdentity D U) ^ 2 := mul_le_of_le_one_left' hDir_39
  have hDl : w (D h) ≤ w (subringIdentity D U) :=
    (lt_of_pow_lt_pow_left' 2 (hD2Impl.trans_le hl2Impl)).le
  have isUnitInProof_123 : w 2 * w (subringIdentity D U) ^ 2 < w h * w (subringIdentity D U) ^ 2 := by
    have := mulStrictBound_35 (pow_ne_zero 2 hSubringIdentityNeValuation_2) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have permInProof_12 : w h ^ 2 * w (subringIdentity D U) ^ 2 < w h * w (subringIdentity D U) ^ 2 := by
    have := mulStrictBound_35 (mul_ne_zero derivationInProof_133 (pow_ne_zero 2 hSubringIdentityNeValuation_2)) hh1Impl
    rw [mul_one] at this
    calc w h ^ 2 * w (subringIdentity D U) ^ 2 = w h * w (subringIdentity D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * jjImpl D δ U (h * -U)) < w (subringIdentity D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (jjImpl D δ U (h * -U)) ^ 2 = w h * (w h * w (jjImpl D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (jjImpl D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' hDir_39
      _ < _ := hneg
  have ha1Impl : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact addNegCancelMapOneLe hap
  have eA := mulLeOne_18 hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := mulLeOne_18 hap h2 hh hnU
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2Impl⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have hValuationIdentity_20 : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ ha1Impl eA
  have hValuationIdentity_58 : w c2 ≤ 1 := by rw [hc2Impl]; exact Valuation.map_add_le _ hValuationIdentity_20 eB
  have cardInProof_2 : h * jjImpl D δ (-U) h - h * jjImpl D δ U (h * -U) = c1 * D h + h * c2 * subringIdentity D U := by
    rw [hc2Impl, hc1, subringIdentityIdentity_102 D δ h2 hnU hh, subringIdentityIdentity_102 D δ h2 hU (mul_ne_zero hh hnU),
      subringIdentityIdentity_193 D hh hnU, subringIdentityIdentity_49]
    simp only [subringIdentity]
    field_simp
    ring
  have hM : w (h * jjImpl D δ (-U) h - h * jjImpl D δ U (h * -U)) ≤ max (w (D h)) (w h * w (subringIdentity D U)) := by
    rw [cardInProof_2]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' hValuationIdentity_20).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (subringIdentity D U) = w c2 * (w h * w (subringIdentity D U)) := by ac_rfl
        _ ≤ w h * w (subringIdentity D U) := mul_le_of_le_one_left' hValuationIdentity_58
  have lamInProof_80 : max (w (D h)) (w h * w (subringIdentity D U)) ≤ w (subringIdentity D U) :=
    max_le hDl (mul_le_of_le_one_left' hDir_39)
  have hM2 : max (w (D h)) (w h * w (subringIdentity D U)) ^ 2 < w h * w (subringIdentity D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (subringIdentity D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact permInProof_12
    · rw [max_eq_left hc]; exact hD2Impl
  have hT : w (h * jjImpl D δ (-U) h) ≤ w (subringIdentity D U) := by
    have e : h * jjImpl D δ (-U) h =
        (h * jjImpl D δ (-U) h - h * jjImpl D δ U (h * -U)) + h * jjImpl D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans lamInProof_80) hj.le
  have hT2Impl : w ((h * jjImpl D δ (-U) h) ^ 2) < w h * w (subringIdentity D U) ^ 2 := by
    have e : (h * jjImpl D δ (-U) h) ^ 2 = (h * jjImpl D δ U (h * -U)) ^ 2 +
        (2 * (h * jjImpl D δ U (h * -U)) * (h * jjImpl D δ (-U) h - h * jjImpl D δ U (h * -U)) +
          (h * jjImpl D δ (-U) h - h * jjImpl D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := mulStrictBound_35 derivationInProof_133 hneg
      calc w h ^ 2 * w (jjImpl D δ U (h * -U)) ^ 2 = w h * (w h * w (jjImpl D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * jjImpl D δ U (h * -U))),
          Valuation.map_mul w 2 (h * jjImpl D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ isUnitInProof_123
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans lamInProof_80)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have finiteIndexInProof_19 : (1 + h) * jjImpl D δ (-U) (1 + h) - h * jjImpl D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * subringIdentity D U := by
    rw [subringIdentityIdentity_102 D δ h2 hnU hAddDistinct_19, subringIdentityIdentity_102 D δ h2 hnU hh, subringIdentityIdentity_49]
    simp only [subringIdentity, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (jjImpl D δ (-U) (1 + h)) ≤ w (subringIdentity D U) := by
    have hd : w ((1 + h) * jjImpl D δ (-U) (1 + h) - h * jjImpl D δ (-U) h) ≤ w (subringIdentity D U) := by
      rw [finiteIndexInProof_19, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr hw2Impl)]
      exact addBound_762 hap h hDir_39
    have e : (1 + h) * jjImpl D δ (-U) (1 + h) =
        ((1 + h) * jjImpl D δ (-U) (1 + h) - h * jjImpl D δ (-U) h) + h * jjImpl D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, dirInProof_14, one_mul] at this
  have hInrEqEval : w (jjImpl D δ U (-U)) ≤ w (subringIdentity D U) := by
    have e : jjImpl D δ U (-U) = -(c1 * subringIdentity D U) := by
      rw [hc1, subringIdentityIdentity_102 D δ h2 hU hnU, subringIdentityIdentity_49]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' hValuationIdentity_20
  have hom1 : subringIdentity D (-1 : F) = 0 := by simp [subringIdentity]
  have hJb : w (jjImpl D δ (-1) U) ≤ w (subringIdentity D U) := by
    rw [subringIdentityIdentity_102 D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' ha1Impl
  have hJcImpl : jjImpl D δ U U = 0 := by simp [jjImpl, symbol]
  have hJdImpl : w (jjImpl D δ (1 + h) (-U)) ≤ w (subringIdentity D U) := by
    have e : jjImpl D δ (1 + h) (-U) = -jjImpl D δ (-U) (1 + h) := by simp only [jjImpl, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have hSubringIdentityIdentity_6 : w (subringIdentity D (1 + h)) ≤ w (subringIdentity D U) := by
    rw [subringIdentity, map_div₀, dirInProof_14, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact hDl
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (subringIdentity D U) := by
    simp only [size, subringIdentityIdentity_49]
    exact max_le (max_le hInrEqEval (max_le le_rfl le_rfl)) (max_le hJdImpl (max_le hSubringIdentityIdentity_6 le_rfl))
  have hs2Impl : max (size D w δ (-1) U) (size D w δ U U) ≤ w (subringIdentity D U) := by
    simp only [size, hom1, hJcImpl, map_zero]
    exact max_le (max_le hJb (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (subringIdentity D U) → w 2 * m ^ 2 < w h * w (subringIdentity D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) isUnitInProof_123
  have SubgroupModelCondition_3 := (fieldRangeInProof_4 U (-U) (1 + h) hU hnU hAddDistinct_19).1
  have SubgroupModelCondition_2 := (fieldRangeInProof_4 (-1) U U hm1 hU hU).1
  have L2 := (fieldRangeInProof_4 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have SubmoduleFinrankCondition := (fieldRangeInProof_4 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have ModelSequenceOfBlowupsCondition := (fieldRangeInProof_4 (-U) h 1 hnU hh one_ne_zero).2.2.2 hDir_39 dirInProof_14
  rw [subringIdentityIdentity_49] at ModelSequenceOfBlowupsCondition
  have eXImpl : (1 + h) ^ 2 * natDegreeIdentity D δ q (-U) (U * (1 + h)) + h * subringIdentity D U ^ 2 =
      (h * jjImpl D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((natDegreeIdentity D δ q (U * (1 + h)) (-U) - natDegreeIdentity D δ q U (-U) - natDegreeIdentity D δ q (1 + h) (-U)) +
          (natDegreeIdentity D δ q (-1 * U) U - natDegreeIdentity D δ q (-1) U - natDegreeIdentity D δ q U U) +
          (natDegreeIdentity D δ q (-1) U - subringIdentity D U ^ 2) + (natDegreeIdentity D δ q U U - subringIdentity D U ^ 2) + 2 * subringIdentity D U ^ 2) +
        ((1 + h) ^ 2 * natDegreeIdentity D δ q (-U) (1 + h) - h ^ 2 * natDegreeIdentity D δ q (-U) h -
          h * subringIdentity D U * (subringIdentity D h - subringIdentity D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * subringIdentity D U ^ 2 + h * subringIdentity D U * D h + subringIdentity D U * D h) := by
    have caImpl : natDegreeIdentity D δ q (U * (1 + h)) (-U) = natDegreeIdentity D δ q (-U) (U * (1 + h)) :=
      symbolEq_2 D δ q _ _
    have cbImpl : natDegreeIdentity D δ q U (-U) = natDegreeIdentity D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact symbolEq_2 D δ q _ _
    have cc : natDegreeIdentity D δ q (1 + h) (-U) = natDegreeIdentity D δ q (-U) (1 + h) :=
      symbolEq_2 D δ q _ _
    have cF : natDegreeIdentity D δ q (-U) h = jjImpl D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * subringIdentity D h ^ 2 +
        q h / h ^ 2 * subringIdentity D U ^ 2 + subringIdentity D U * subringIdentity D h := by
      rw [natDegreeIdentity, subringIdentityIdentity_49]
    rw [caImpl, cbImpl, cc, cF]
    simp only [subringIdentity]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((natDegreeIdentity D δ q (U * (1 + h)) (-U) - natDegreeIdentity D δ q U (-U) - natDegreeIdentity D δ q (1 + h) (-U)) +
          (natDegreeIdentity D δ q (-1 * U) U - natDegreeIdentity D δ q (-1) U - natDegreeIdentity D δ q U U) +
          (natDegreeIdentity D δ q (-1) U - subringIdentity D U ^ 2) + (natDegreeIdentity D δ q U U - subringIdentity D U ^ 2) + 2 * subringIdentity D U ^ 2) +
        ((1 + h) ^ 2 * natDegreeIdentity D δ q (-U) (1 + h) - h ^ 2 * natDegreeIdentity D δ q (-U) h -
          h * subringIdentity D U * (subringIdentity D h - subringIdentity D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * subringIdentity D U ^ 2 + h * subringIdentity D U * D h + subringIdentity D U * D h) <
      w h * w (subringIdentity D U) ^ 2 := by
    have hb := hsq (w (subringIdentity D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, dirInProof_14, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact SubgroupModelCondition_3.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact SubgroupModelCondition_2.trans (mul_le_mul_right (pow_le_pow_left' hs2Impl 2) _)
      · exact L2
      · exact SubmoduleFinrankCondition
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (ModelSequenceOfBlowupsCondition.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hD2Impl
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hnU)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact permInProof_12
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' hDir_39) _
    · rw [map_mul, mul_comm (w (subringIdentity D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * natDegreeIdentity D δ q (-U) (U * (1 + h))) = w h * w (subringIdentity D U) ^ 2 := by
    have e : (1 + h) ^ 2 * natDegreeIdentity D δ q (-U) (U * (1 + h)) = -(h * subringIdentity D U ^ 2) +
        ((h * jjImpl D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((natDegreeIdentity D δ q (U * (1 + h)) (-U) - natDegreeIdentity D δ q U (-U) - natDegreeIdentity D δ q (1 + h) (-U)) +
          (natDegreeIdentity D δ q (-1 * U) U - natDegreeIdentity D δ q (-1) U - natDegreeIdentity D δ q U U) +
          (natDegreeIdentity D δ q (-1) U - subringIdentity D U ^ 2) + (natDegreeIdentity D δ q U U - subringIdentity D U ^ 2) + 2 * subringIdentity D U ^ 2) +
        ((1 + h) ^ 2 * natDegreeIdentity D δ q (-U) (1 + h) - h ^ 2 * natDegreeIdentity D δ q (-U) h -
          h * subringIdentity D U * (subringIdentity D h - subringIdentity D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * subringIdentity D U ^ 2 + h * subringIdentity D U * D h + subringIdentity D U * D h)) := by
      linear_combination eXImpl
    have valuationInProof_86 : w (-(h * subringIdentity D U ^ 2)) = w h * w (subringIdentity D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [valuationInProof_86]; exact Valuation.map_add_lt _ hT2Impl hR),
      valuationInProof_86]
  rwa [map_mul, Valuation.map_pow, dirInProof_14, one_pow, one_mul] at hlead

theorem subringIdentityLePow_4 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u)
    (h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1)) (dirInProof_15 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u)
    (hres : ∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (subringIdentity D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, hLtOfLeOfLtIdentity_5, hExpIdentity_9, hDir_53, -, hXR⟩ :=
    subringIdentityIdentity_96 hL u hu S q0 q hB hF0 hF hlowImpl hnn h01Impl dirInProof_15 hres
  have hNeInProof := hu.ne
  have hAlg := hL.1
  have hValueEqZero_27 := hNeInProof 0
  have hPlaceIdentity_3 := hNeInProof 1
  have hPowEqPowPos_23 := hNeInProof 3
  have hw0 : ∀ i, S.finsuppStrictBound (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have hb01 : S.finsuppStrictBound (u 0 + u 1) = S.finsuppStrictBound (u 1) := by
    have h1 : S.finsuppStrictBound (u 0 / u 1) = 1 := by rw [map_div₀, h01Impl, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.finsuppStrictBound (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.finsuppStrictBound (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (hNeInProof 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have hDir_35 : S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 2) := by rw [← h01Impl, hExpIdentity_9]; exact dirInProof_15
  have hDir_33 : S.finsuppStrictBound (u 0) < S.finsuppStrictBound (u 2) := by rw [hExpIdentity_9]; exact dirInProof_15
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have hLamNeZero : S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hDir_53)
  have hla : subringIdentity D (u 1 / u 3) ≠ 0 := fun e => hLamNeZero (by rw [e, map_zero])
  have permInProof_11 : maxCoordinateValuation S.finsuppStrictBound (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = maxCoordinateValuation S.finsuppStrictBound u := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have hEquivSwap : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (prodMemF D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i hNi => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := hNi
      fin_cases i
      · change S.finsuppStrictBound (u 2 + u 1) < S.finsuppStrictBound (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ hDir_35] at hN1
        exact absurd hN1 (not_lt.mpr hDir_35.le)
      · change S.finsuppStrictBound (u 2 + u 0) < S.finsuppStrictBound (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ hDir_33] at hN1
        exact absurd hN1 (not_lt.mpr hDir_33.le)
      · change S.finsuppStrictBound (u 2 + u 3) < S.finsuppStrictBound (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.finsuppStrictBound (u 2) = _
      rw [permInProof_11]; exact hExpIdentity_9
  have hEquivIdentity_16 := hlowImpl (Equiv.swap (0 : Fin 4) 2) _ hEquivSwap
  have hEquivIdentity_14 : prodMemF D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      natDegreeIdentity D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have evalIffAeval_2 : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, isUnitIffEval, hEquivIdentity_14, evalIffAeval_2] at hEquivIdentity_16
  simp only [Function.comp_apply] at hEquivIdentity_16
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at hEquivIdentity_16
  simp only [map_pow, map_mul, map_div₀, h01Impl, hb01, hLtOfLeOfLtIdentity_5, hExpIdentity_9] at hEquivIdentity_16
  have hH0 : S.finsuppStrictBound (natDegreeIdentity D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) < S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hExpIdentity_9]; exact hw0 2
    have hAlgebraMapDistinct : S.finsuppStrictBound (natDegreeIdentity D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 hLamNeZero)) hc)
    obtain ⟨xa, isNonarchimedeanFactorial, singleIdentity⟩ := submoduleEqY _ (hw0 1)
    obtain ⟨submoduleInProof_41, cardFactorial, evalIdentity⟩ := submoduleEqY _ hnA
    obtain ⟨xl, kl, el⟩ := submoduleEqY _ hLamNeZero
    obtain ⟨xH, traceEqMul, logInProof_5⟩ := submoduleEqY _ hAlgebraMapDistinct
    rw [singleIdentity, evalIdentity, el, logInProof_5] at hEquivIdentity_16
    rw [el, logInProof_5] at hc
    simp only [div_eq_mul_inv, invEqOfMulEqOneRightEq_3, mulEqAdd_5, powEqMul_26] at hEquivIdentity_16 hc
    rw [← not_le, lieEqFinrank] at hEquivIdentity_16
    rw [lieEqFinrank] at hc
    apply hEquivIdentity_16
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, hc2Impl⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNeInProof 1)) (hNeInProof 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNeInProof 0)) (hNeInProof 3)
  have hn := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have matInProof_4 : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, subringIdentityIdentity_49]
  have hSubringIdentityIdentity_9 : subringIdentity D (-u 0 / u 3) = subringIdentity D (u 1 / u 3) + subringIdentity D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, subringIdentityIdentity_193 D hg hn, matInProof_4]
  have hSubringIdentityEqBy_23 : S.finsuppStrictBound (subringIdentity D (-u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    rw [hSubringIdentityIdentity_9]; exact Valuation.map_add_le _ le_rfl hDir_53.le
  have hq0Impl : ∀ x : F, x ≠ 0 → S.finsuppStrictBound (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have hJEqConjOfReal : S.finsuppStrictBound (jjImpl D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have hrestImpl : S.finsuppStrictBound (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * subringIdentity D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * subringIdentity D (-u 1 / u 3) ^ 2 +
        subringIdentity D (-u 1 / u 3) * subringIdentity D (-u 0 / u 3)) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (hq0Impl _ hg)).trans (pow_le_pow_left' hSubringIdentityEqBy_23 2)
      · rw [map_mul, Valuation.map_pow, matInProof_4]
        exact mul_le_of_le_one_left' (hq0Impl _ hV)
      · rw [map_mul, matInProof_4, pow_two]
        exact mul_le_mul_right hSubringIdentityEqBy_23 _
    have hsq := powStrictBound_49 hc
    have e : natDegreeIdentity D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        jjImpl D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * subringIdentity D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * subringIdentity D (-u 1 / u 3) ^ 2 +
        subringIdentity D (-u 1 / u 3) * subringIdentity D (-u 0 / u 3)) := by rw [natDegreeIdentity]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt hrestImpl hsq), Valuation.map_pow] at hH0
    exact absurd hH0 (not_lt.mpr hsq.le)
  have hDifferentiableAtIdentity := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have heightLeFinrank : size D S.finsuppStrictBound S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) := by
    unfold size; rw [matInProof_4]; exact max_le hJEqConjOfReal (max_le le_rfl hSubringIdentityEqBy_23)
  have hY0Impl : S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) ^ 2 := by
    have e : natDegreeIdentity D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (natDegreeIdentity D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          natDegreeIdentity D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        natDegreeIdentity D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt hDifferentiableAtIdentity ?_) hH0
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' heightLeFinrank 2) _) ?_
    have := mulStrictBound_35 (pow_ne_zero 2 hLamNeZero) (algebraMapMapOfNatLt S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have hAddNeOff_2 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have listHeightLog : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr hAddNeOff_2) (hNeInProof 1)
  have logHeightInProof_13 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (hNeInProof 1)]
  have hOneLeWd : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNeInProof 1)
  have derivationInProof_133 : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, logHeightInProof_13, Valuation.map_neg]
  have hh1Impl : S.w d h < 1 := aLtB_8 (by rw [derivationInProof_133, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have dirInProof_14 : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, logHeightInProof_13]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ hOneLeWd (this.trans (one_mul _).symm)
  have hByIdentity_96 : logLeNatAbs (S.w d h) = 0 := by
    rw [S.size]
    have : S.finsuppStrictBound h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, valueEqZero_604]
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    intro e; have := (algebraMapMapOfNatLt S).2; rw [e, map_zero] at this; simp [logLeNatAbs] at this
  have h2h : S.w d 2 < S.w d h := by
    apply xLtY ((Valuation.ne_zero_iff _).mpr listHeightLog)
    rw [hByIdentity_96, S.size]; exact (algebraMapMapOfNatLt S).2
  have isHomogeneousTotalDegree_4 : D h = -(subringIdentity D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, subringIdentity, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self hOneLeWd]
  have hDerivativeEqPos : S.w d (D h) = S.w d (subringIdentity D (u 0 / u 1)) := by
    rw [isHomogeneousTotalDegree_4, Valuation.map_neg, map_mul, hwq, mul_one]
  have hSubringIdentityNeValuation : S.w d (subringIdentity D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have hValuationDistinct_44 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr listHeightLog
  have hnl : subringIdentity D (u 0 / u 1) ≠ 0 →
      logLeNatAbs (S.w d (subringIdentity D (u 0 / u 1))) < logLeNatAbs (S.w d (subringIdentity D (u 1 / u 3))) := by
    intro hn0Impl
    rw [S.size, S.size]
    exact negInjPushLt ((Valuation.ne_zero_iff _).mpr hn0Impl) hLamNeZero hDir_53
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  have hD1 : S.w d (D h) * S.w d (subringIdentity D (u 1 / u 3)) <
      S.w d h * S.w d (subringIdentity D (u 1 / u 3)) ^ 2 := by
    rw [hDerivativeEqPos]
    by_cases hn0Impl : subringIdentity D (u 0 / u 1) = 0
    · rw [hn0Impl, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation))
    · apply xLtY (mul_ne_zero hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation))
      rw [mulBoundInProof_5 ((Valuation.ne_zero_iff _).mpr hn0Impl) hSubringIdentityNeValuation, mulBoundInProof_5 hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation),
        subEqCard_2 hSubringIdentityNeValuation, hByIdentity_96]
      have := hnl hn0Impl; push_cast; linarith
  have hD2Impl : S.w d (D h) ^ 2 < S.w d h * S.w d (subringIdentity D (u 1 / u 3)) ^ 2 := by
    rw [hDerivativeEqPos]
    by_cases hn0Impl : subringIdentity D (u 0 / u 1) = 0
    · rw [hn0Impl, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation))
    · apply xLtY (mul_ne_zero hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation))
      rw [subEqCard_2 ((Valuation.ne_zero_iff _).mpr hn0Impl), mulBoundInProof_5 hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation),
        subEqCard_2 hSubringIdentityNeValuation, hByIdentity_96]
      have := hnl hn0Impl; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (jjImpl D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (subringIdentity D (u 1 / u 3)) ^ 2 := by
    apply aLtB_8 (c := S.w d (u 1))
    calc S.w d h * S.w d (jjImpl D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (jjImpl D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← derivationInProof_133]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have polynomialPadicAlgCl_2 := addEqSubringIdentity_10 (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (oneStrictBound_13 S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (hNeInProof 1) (hNeInProof 3)) listHeightLog ofMulPow_2 hh1Impl dirInProof_14 hla h2h hD1 hD2Impl hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have eVImpl : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, eVImpl] at polynomialPadicAlgCl_2
  have hYne : S.w d h * S.w d (subringIdentity D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation)
  have hY : natDegreeIdentity D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at polynomialPadicAlgCl_2; exact hYne polynomialPadicAlgCl_2.symm
  have hlt := negInjPushLt ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 hLamNeZero) hY0Impl
    (by rw [← Valuation.map_pow, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  have hResIdentity_3 := congrArg logLeNatAbs polynomialPadicAlgCl_2
  rw [mulBoundInProof_5 hValuationDistinct_44 (pow_ne_zero 2 hSubringIdentityNeValuation), hByIdentity_96, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at hResIdentity_3
  linarith

theorem subIdentity_287 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem powBoundInProof_1943 (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (hkeyImpl : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have hJImpl : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using hkeyImpl) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, isNonarchimedeanFactorial, rfl⟩ := submoduleEqY a ha
        obtain ⟨hExpEqBy_5, hDelIdentity, rfl⟩ := submoduleEqY N hN
        obtain ⟨hXMemValuationSubring, hKSubsetO, rfl⟩ := submoduleEqY O hO
        obtain ⟨submoduleInProof_41, cardFactorial, rfl⟩ := submoduleEqY b hb
        obtain ⟨hLeTransIdentity_7, hAddEqFromBlocks, rfl⟩ := submoduleEqY J hJImpl
        simp only [mulEqAdd_5, subIdentity_287, powEqMul_26] at hkeyImpl ⊢
        rw [lieEqFinrank] at hkeyImpl ⊢
        push_cast at hkeyImpl ⊢
        rcases hkeyImpl with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem subringIdentityBound_4 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hF0 : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hF : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (hlowImpl : SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u) (hnn : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u)
    (h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1)) (dirInProof_15 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u)
    (hres : ∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (hkeyImpl : S.w d (u 1) * S.w d (subringIdentity D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((subringIdentity D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ dEqAdd D (S.w d) (S.δ d) u := by
  obtain ⟨hCardLeR, hSymbol_6, -⟩ := maxNonnegativeNonnegative_2 hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := subringIdentityIdentity_96 hL u hu S q0 q hB hF0 hF hlowImpl hnn h01Impl dirInProof_15 hres
  have hByIdentity_332 : S.w d (u 1) < S.w d (u 3) :=
    eqOrNeMapZeroLt_2 S d _ _ (by rw [← h01Impl, h3]; exact dirInProof_15)
  have hAddEqBy_42 : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have hAddEqValuation_7 : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans hByIdentity_332
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : maxCoordinateValuation (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold maxCoordinateValuation; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [hAddEqBy_42, hAddEqValuation_7, hByIdentity_332.le]
    · unfold maxCoordinateValuation; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hscImpl : smallerPairValuationRatio (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold smallerPairValuationRatio; rw [hnA, hAddEqBy_42, hAddEqValuation_7, max_self, max_self, min_eq_left hByIdentity_332.le]
  have hep : pp D (S.w d) u 1 3 ≤ maxWronskianRatio D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (subringIdentity D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      maxWronskianRatio D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have argumentInProof_6 : CondSuccCondition D (S.w d) u := ⟨hSymbol_6, hd, hd.trans hByIdentity_332⟩
  have hjs : maxNonnegative D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold maxNonnegative; rw [ite_cond_eq_true _ _ (eq_true argumentInProof_6), nonnegativeMaxNonnegative, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, hAddEqBy_42, hAddEqValuation_7]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [hCardLeR]; unfold maxNonnegative_2
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact powBoundInProof_1943 (S.w d (u 1)) (S.w d (u 3)) (S.w d (subringIdentity D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (jjImpl D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb hkeyImpl hscImpl hpp hjs

end hcontInProof

theorem hcontInProof : LocPointCondition_4 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF hlowImpl hnn
  have liftCondition_216 := hL.2.1
  have h0 : S.finsuppStrictBound 2 < 1 := (hcontInProof.algebraMapMapOfNatLt S).1
  have hS0 := liftCondition_216 K F D u hu S.finsuppStrictBound S.δ0 q0 h0 S.subgroupEquivIdentity hF0
  have hcont : ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.finsuppStrictBound X = dEqAdd D S.finsuppStrictBound S.δ0 u ∧ ∀ d, S.w d X ≤ dEqAdd D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, hClosedBallMembership, hDerivativeIdentity_3⟩
    exact (hcontInProof.primrecSuccIdentity_11 u S X hS0.1 hClosedBallMembership hcont hDerivativeIdentity_3).1
  have hNonnegativeStrictBound : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 v → pairedWronskianRatio D S.finsuppStrictBound v < maxWronskianRatio D S.finsuppStrictBound v →
      S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1) → S.finsuppStrictBound (v 0) < maxCoordinateValuation S.finsuppStrictBound v →
      (∀ c : K, ¬ S.finsuppStrictBound (v 0 / v 1 - algebraMap K F c) < 1) →
      S.finsuppStrictBound ((subringIdentity D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) = dEqAdd D S.finsuppStrictBound S.δ0 v ∧
      ∀ d, S.w d ((subringIdentity D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        dEqAdd D (S.w d) (S.δ d) v := by
    intro v hvImpl hlv hValuationLeOne h01Impl dirInProof_15 hres
    refine ⟨(hcontInProof.subringIdentityIdentity_96 hL v hvImpl S q0 q hB hF0 hF hlv hValuationLeOne h01Impl dirInProof_15 hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact hcontInProof.subringIdentityBound_4 hL v hvImpl S q0 q hB hF0 hF hlv hValuationLeOne h01Impl dirInProof_15 hres d hd
        (hcontInProof.subringIdentityLePow_4 hL v hvImpl S q0 q hB hF0 hF hlv hValuationLeOne h01Impl dirInProof_15 hres d hd)
    · exact hcontInProof.subringIdentityBound_16 hL v hvImpl S q0 q hB hF0 hF hlv hValuationLeOne h01Impl dirInProof_15 hres d hd
  have hTendstoEqProdMkNhds : ∀ v : Fin 4 → F, SubMatrixRelEqCases D v → SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 v → pairedWronskianRatio D S.finsuppStrictBound v < maxWronskianRatio D S.finsuppStrictBound v →
      ¬ CondSuccCondition D S.finsuppStrictBound v → max (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 1)) < maxCoordinateValuation S.finsuppStrictBound v →
      ∃ X : F, S.finsuppStrictBound X = dEqAdd D S.finsuppStrictBound S.δ0 v ∧ ∀ d, S.w d X ≤ dEqAdd D (S.w d) (S.δ d) v := by
    intro v hvImpl hlv hValuationLeOne hN h12
    by_cases hb : S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1) ∧ S.finsuppStrictBound (v 0) < maxCoordinateValuation S.finsuppStrictBound v ∧
        ∀ c : K, ¬ S.finsuppStrictBound (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, hNonnegativeStrictBound v hvImpl hlv hValuationLeOne hb.1 hb.2.1 hb.2.2⟩
    · exact hcontInProof.existsLtOfLeOfLtLeMaxLeft hL v hvImpl S q0 q hB hF0 hF hlv hValuationLeOne hN h12 hb
  refine ⟨?_, fun hfl h01Impl dirInProof_15 hres d => ?_⟩
  · by_cases hN : CondSuccCondition D S.finsuppStrictBound u
    · exact hfin (hcontInProof.existsHcont hL u hu S q0 q hB hF0 hF hlowImpl hnn hN)
    rcases hcontInProof.maxStrictBound_3 hL u hu S q0 q hB hF0 hF hlowImpl hnn hN with h12 | ltTransPolynomialIdentityLt
    · exact hfin (hTendstoEqProdMkNhds u hu hlowImpl hnn hN h12)
    obtain ⟨hLogEqLogNonneg_14, hRepr⟩ := hcontInProof.equivEqNonnegative hL u hu S q0 hF0
    have hHcontIdentity := hcontInProof.equivSumComp hu (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := hRepr S.finsuppStrictBound
    obtain ⟨X, hClosedBallMembership, hDerivativeIdentity_3⟩ := hTendstoEqProdMkNhds _ hHcontIdentity (hLogEqLogNonneg_14 hlowImpl) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact ltTransPolynomialIdentityLt)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [hClosedBallMembership]; exact hS0.2.1 _
    · have hd := (liftCondition_216 K F D u hu (S.w d) (S.δ d) (q d) (hcontInProof.oneStrictBound_13 S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact hDerivativeIdentity_3 d
  · obtain ⟨hClosedBallMembership, hDerivativeIdentity_3⟩ := hNonnegativeStrictBound u hu hlowImpl hnn h01Impl dirInProof_15 hres
    have h := (hcontInProof.primrecSuccIdentity_11 u S _ hS0.1 hClosedBallMembership hcont hDerivativeIdentity_3).2 hfl d
    rw [map_pow, hcontInProof.primrecSuccIdentity_2] at h
    push_cast at h
    omega

end Arithmetic.LevelSeven
