import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField


namespace submoduleInProof_516

def submoduleInProof_673 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem primrecSuccBound_8 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (hle : γ ≤ γ') : primrecSucc γ' ≤ primrecSucc γ := by
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem unfoldPrimrecSuccEq_2 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (ho : primrecSucc γ = primrecSucc γ') : γ = γ' := by
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem valuationNeZeroIffEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.finsuppStrictBound g) : ∀ d, S.w d g = S.finsuppStrictBound g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have hn0Impl : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ primrecSucc (S.w e g) := by
    intro e
    have := primrecSuccBound_8 (hn e) hn0Impl (S.size e g) (h e)
    rw [S.hPrimrecSuccEqZero g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => primrecSucc (S.w e g) := S.fin g
  have hzeroImpl : primrecSucc (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact unfoldPrimrecSuccEq_2 (hn d) hn0Impl (S.size d g) (by rw [hzeroImpl, S.hPrimrecSuccEqZero g])

theorem oneStrictBound_121 {γ : Γ} (h : logLeNatAbs γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [logLeNatAbs] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [logLeNatAbs, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem valueNeg_11 {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) (h : γ < 1) : logLeNatAbs γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : logLeNatAbs (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [logLeNatAbs, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [primrecSucc, h0]
    rw [e] at subgroupZMod_3
    exact neg_eq_zero.mp subgroupZMod_3
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem zeroLtIffValuationLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.finsuppStrictBound y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have distInProof_13 : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using distInProof_13
  have hg : S.finsuppStrictBound (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.finsuppStrictBound (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := valueNeg_11 hg0 (S.hPrimrecSuccEqZero _) hg
  rw [← S.size d] at hlg
  have hd := oneStrictBound_121 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ distInProof_13).mp hd

theorem maxIdentity_180 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem oneIdentity_346 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) :
    firstPairValuationRatio (S.w d) c < 1 ∧ firstPairValuationRatio (S.w d) (existsFrameFlat c) = 1 := by
  have inlInr : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
    rw [maxIdentity_180]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    have h : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := (div_lt_one₀ inlInr).mp hem
    rw [maxIdentity_180] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, hjle⟩ : ∃ j, S.finsuppStrictBound (c j) = max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hd0Impl := zeroLtIffValuationLt S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) h01Impl)
  have hd1Impl := zeroLtIffValuationLt S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) h01Impl)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt hd0Impl hd1Impl) (hjle _)
  have hNdImpl : maxCoordinateValuation (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [maxIdentity_180, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold firstPairValuationRatio
    rw [hNdImpl]
    exact (div_lt_one₀ hpos).mpr hlt
  · have valuationCondition_95 : maxCoordinateValuation (S.w d) (existsFrameFlat c) = maxCoordinateValuation (S.w d) c := by
      rw [maxIdentity_180, maxIdentity_180 (S.w d) c, max_comm]
      simp [existsFrameFlat]
    unfold firstPairValuationRatio
    rw [valuationCondition_95, hNdImpl]
    simp only [existsFrameFlat]
    exact div_self hpos.ne'


theorem algebraMapInProof_140 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a)) ∧
      xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a)) ∧
      padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegativeNonnegative D (S.w d) (S.δ d) (resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a)) ∧
      (firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := zeroLtIffValuationLt S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, residueEqZero_2, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, residueEqZero_2, fun hem => ?_⟩
  by_contra hNeInProof
  have hacc : ∀ b : Fin 4 → F, existsFrameFlat (existsFrameFlat b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have hotherImpl : resultantIffRoots s' (evalEqZero_3 (algebraMap K F z) i a) =
      existsFrameFlat (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [resultantIffRoots, hacc] at hNeInProof ⊢
  have aevalElim_16 := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw0 S.subgroupEquivIdentity hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := oneIdentity_346 S d (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) aevalElim_16.ne hem
  have hR : ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a))) := by
    rw [← hotherImpl]; exact hs'
  unfold ToMultisetCondition at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem ofLexIdentity_24 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold logLeNatAbs; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem primrecSuccEqOfLex_12 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold primrecSucc; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem xLtY_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_24, ofLexIdentity_24] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem withZeroNeZeroIffExistsLe_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_24, ofLexIdentity_24]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem withZeroNeZeroIffExistsLt_8 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_24, ofLexIdentity_24]
  rw [primrecSuccEqOfLex_12, primrecSuccEqOfLex_12, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem mulEqAdd_76 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, ofLexIdentity_24, ofLexIdentity_24, ofLexIdentity_24,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem powEqMul_93 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, ofLexIdentity_24]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_76 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem maxIdentity_192 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (withZeroNeZeroIffExistsLe_2 hx hy h)]
  · rw [max_eq_left h, max_eq_left (withZeroNeZeroIffExistsLe_2 hy hx h)]

theorem minIdentity_19 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (min x y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (withZeroNeZeroIffExistsLe_2 hx hy h)]
  · rw [min_eq_right h, min_eq_right (withZeroNeZeroIffExistsLe_2 hy hx h)]

theorem minPosInProof_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem powIffEquivPerm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    eighthPowerGapRatio w b < smallerPairValuationRatio w b ^ 8 ↔
      w (eighthPowerDifference b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < maxCoordinateValuation w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold eighthPowerGapRatio smallerPairValuationRatio
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem minIdentity_18 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    logLeNatAbs (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (logLeNatAbs (w (b 0))) (logLeNatAbs (w (b 1)))) (max (logLeNatAbs (w (b 2))) (logLeNatAbs (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [minIdentity_19, maxIdentity_192 (h 0) (h 1), maxIdentity_192 (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem powStrictBound_70 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8)
    (d : S.Dir) : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (minPosInProof_3 w b hb))
  rw [powIffEquivPerm _ b hb] at h ⊢
  by_cases hbe : eighthPowerDifference b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.finsuppStrictBound (eighthPowerDifference b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (eighthPowerDifference b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) =
      S.finsuppStrictBound (b i) := by
    rcases max_choice (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h1 | h1 <;>
    rcases max_choice (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : primrecSucc (S.finsuppStrictBound (eighthPowerDifference b)) =
      primrecSucc (min (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  have hM0Impl : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (minPosInProof_3 w b hb)
  have hl := withZeroNeZeroIffExistsLt_8 h0 (hM _) ho h
  apply xLtY_5 hd (hM _)
  rw [powEqMul_93 (hM0Impl _), minIdentity_18 _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem withZeroNeZeroIffExistsLt_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [logLeNatAbs, logLeNatAbs, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem withZeroNeZeroIffExistsLt_9 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [primrecSucc, primrecSucc, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [logLeNatAbs, logLeNatAbs, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem neZeroIffSizeLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) : S.w d x < S.w d y := by
  apply withZeroNeZeroIffExistsLt_5 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact withZeroNeZeroIffExistsLt_9 (S.finsuppStrictBound.ne_zero_iff.mpr hx) (S.finsuppStrictBound.ne_zero_iff.mpr hy)
    ((S.hPrimrecSuccEqZero x).trans (S.hPrimrecSuccEqZero y).symm) h

theorem keyLinearCombinationEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h8Impl : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right h8Impl, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have h8Impl : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left h8Impl, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem neZeroIffLtOfLtOfLeEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (d : S.Dir) :
    S.w d (c 3) = maxCoordinateValuation (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.finsuppStrictBound (c j) ≠ 0 := fun j => S.finsuppStrictBound.ne_zero_iff.mpr (hc j)
  have hnA : 0 < maxCoordinateValuation S.finsuppStrictBound c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 3))
  have hm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := by
    have h := hem
    rw [firstPairValuationRatio] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : maxCoordinateValuation S.finsuppStrictBound c ≤
      max (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) := by
    unfold maxCoordinateValuation
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := keyLinearCombinationEq S.finsuppStrictBound c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have analyticAtInProof : S.w d (c 0) < S.w d (c 3) :=
    neZeroIffSizeLt S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    neZeroIffSizeLt S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := keyLinearCombinationEq (S.w d) c heq (lt_of_lt_of_le analyticAtInProof (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact analyticAtInProof.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem uIdentity_27 {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem ofLexIdentity_20 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqOfLex_16 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem mulEqAdd_118 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [← WithZero.coe_mul, ofLexIdentity_20, ofLexIdentity_20, ofLexIdentity_20,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem uIdentityWithZeroEq {γ : Γ} (h : γ ≠ 0) : logLeNatAbs γ⁻¹ = -logLeNatAbs γ := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  rw [← WithZero.coe_inv, ofLexIdentity_20, ofLexIdentity_20, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem subIdentity_194 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ / γ') = logLeNatAbs γ - logLeNatAbs γ' := by
  rw [div_eq_mul_inv, mulEqAdd_118 h (inv_ne_zero h'), uIdentityWithZeroEq h',
    sub_eq_add_neg]

theorem powEqMul_76 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, ofLexIdentity_20]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_118 (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem uIdentityWithZeroLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [ofLexIdentity_20, ofLexIdentity_20]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem uIdentityWithZeroLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [ofLexIdentity_20, ofLexIdentity_20] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem uIdentityNegInjLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hl : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [ofLexIdentity_20, ofLexIdentity_20]
  rw [primrecSuccEqOfLex_16, primrecSuccEqOfLex_16, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem maxIdentity_272 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (max γ γ') = max (logLeNatAbs γ) (logLeNatAbs γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (uIdentityWithZeroLe h h' hl)]
  · rw [max_eq_left hl, max_eq_left (uIdentityWithZeroLe h' h hl)]

theorem minIdentity_10 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (min γ γ') = min (logLeNatAbs γ) (logLeNatAbs γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (uIdentityWithZeroLe h h' hl)]
  · rw [min_eq_right hl, min_eq_right (uIdentityWithZeroLe h' h hl)]

theorem valueEqZero_1304 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_20]
  rfl

theorem primrecSuccEqZero_164 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex_16]
  rfl

theorem primrecSuccIdentity_230 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  obtain ⟨v, rfl⟩ := uIdentity_27 h'
  rw [← WithZero.coe_mul, primrecSuccEqOfLex_16, primrecSuccEqOfLex_16, primrecSuccEqOfLex_16,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem primrecSuccIdentity_92 {γ : Γ} (h : γ ≠ 0) : primrecSucc γ⁻¹ = -primrecSucc γ := by
  obtain ⟨u, rfl⟩ := uIdentity_27 h
  rw [← WithZero.coe_inv, primrecSuccEqOfLex_16, primrecSuccEqOfLex_16, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem primrecSuccEqZero_165 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = 0)
    (ho' : primrecSucc γ' = 0) : primrecSucc (γ / γ') = 0 := by
  rw [div_eq_mul_inv, primrecSuccIdentity_230 h (inv_ne_zero h'), primrecSuccIdentity_92 h', ho, ho']
  rfl

theorem primrecSuccEqZero_41 {γ : Γ} (h : γ ≠ 0) (ho : primrecSucc γ = 0) (n : ℕ) : primrecSucc (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, primrecSuccEqZero_164]
  | succ n ih => rw [pow_succ, primrecSuccIdentity_230 (pow_ne_zero n h) h, ih, ho]; rfl

theorem primrecSuccEqZero_56 {γ γ' : Γ} (ho : primrecSucc γ = 0) (ho' : primrecSucc γ' = 0) :
    primrecSucc (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_59 {γ γ' : Γ} (ho : primrecSucc γ = 0) (ho' : primrecSucc γ' = 0) :
    primrecSucc (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem maxNeZero_2 {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem minNeZero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem mulEqAdd_108 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeNatAbs (w (x * y)) = logLeNatAbs (w x) + logLeNatAbs (w y) := by
  rw [map_mul, mulEqAdd_118 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem subIdentity_241 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : logLeNatAbs (w (x / y)) = logLeNatAbs (w x) - logLeNatAbs (w y) := by
  rw [map_div₀, subIdentity_194 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem powEqMul_116 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : logLeNatAbs (w (x ^ n)) = n * logLeNatAbs (w x) := by
  rw [map_pow, powEqMul_76 ((Valuation.ne_zero_iff w).2 hx)]

theorem maxIdentity_121 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem maxIdentityMaxCommEq_3 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_121, maxIdentity_121]
  exact max_comm _ _

theorem powIdentity_1151 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem lamIdentity_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam coordinateWronskian
  field_simp
  try ring

theorem equivPermIdentity_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c)) + 2 ^ 3 * (coordinateWronskian D c 3 1 / (c 1 * c 3)) := by
  unfold eighthPowerDifference
  rw [Derivation.leibniz_div, map_sub, powIdentity_1151, powIdentity_1151,
    powIdentity_1151]
  simp only [smul_eq_mul]
  unfold coordinateWronskian
  field_simp
  try ring

theorem equivPermIdentity_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : eighthPowerDifference c ≠ 0) :
    D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * coordinateWronskian D c 3 2 / (c 3 * eighthPowerDifference c) := by
  have e : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, powIdentity_1151, powIdentity_1151]
  simp only [smul_eq_mul]
  unfold coordinateWronskian
  field_simp
  try ring

theorem symbolEqMul_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem mulBoundInProof_351 {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem eNeMax {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (h2 : (2 : F) ≠ 0) (hw2Impl : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : eighthPowerDifference c ≠ 0) (hp : coordinateWronskian D c 0 1 ≠ 0) (hp' : coordinateWronskian D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : ToMultisetCondition D w δ c) (hz : maxNonnegative_3 D w δ c = X ^ 2) (hI : eighthPowerGapRatio w c < smallerPairValuationRatio w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (coordinateWronskian D c i j) ≤ E) ∧
      max (logLeNatAbs (w (coordinateWronskian D c 0 1))) (logLeNatAbs (w (coordinateWronskian D c 2 3))) + logLeNatAbs E - 4 * logLeNatAbs (maxCoordinateValuation w c) ≤ logLeNatAbs X ∧
      2 * logLeNatAbs E + logLeNatAbs (w (eighthPowerDifference c)) - 6 * logLeNatAbs (maxCoordinateValuation w c) -
        6 * min (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1)))) (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) <
        logLeNatAbs X ∧
      logLeNatAbs (w (eighthPowerDifference c)) <
        8 * min (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1)))) (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) := by
  have hvImpl : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) :=
    ⟨_, rfl⟩
  have hEle : ∀ i j, w (coordinateWronskian D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE0 : E ≠ 0 := by
    intro h
    have := hEle 0 1
    rw [h] at this
    exact hvImpl hp (le_antisymm this zero_le)
  have hM0Impl : max (w (c 0)) (w (c 1)) ≠ 0 := maxNeZero_2 (hvImpl (hc 0))
  have inlInr : max (w (c 2)) (w (c 3)) ≠ 0 := maxNeZero_2 (hvImpl (hc 2))
  have hMaxIdentity_50 : logLeNatAbs (max (w (c 0)) (w (c 1))) = max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))) :=
    maxIdentity_272 (hvImpl (hc 0)) (hvImpl (hc 1))
  have hMaxIdentity_49 : logLeNatAbs (max (w (c 2)) (w (c 3))) = max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3))) :=
    maxIdentity_272 (hvImpl (hc 2)) (hvImpl (hc 3))
  have hOrderOfEqP : primrecSucc (max (w (c 0)) (w (c 1))) = 0 := primrecSuccEqZero_56 (subgroupZMod_3 _) (subgroupZMod_3 _)
  have hNo : primrecSucc (max (w (c 2)) (w (c 3))) = 0 := primrecSuccEqZero_56 (subgroupZMod_3 _) (subgroupZMod_3 _)
  have hT : maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    maxIdentity_121 w c
  have hT0Impl : maxCoordinateValuation w c ≠ 0 := by rw [hT]; exact maxNeZero_2 hM0Impl
  have isOpenInProof_32 : primrecSucc (maxCoordinateValuation w c) = 0 := by rw [hT]; exact primrecSuccEqZero_56 hOrderOfEqP hNo
  have hMaxIdentity_39 : logLeNatAbs (maxCoordinateValuation w c) = max (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
      (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) := by
    rw [hT, maxIdentity_272 hM0Impl inlInr, hMaxIdentity_50, hMaxIdentity_49]
  have hValueNeZero_27 : maxWronskianRatio D w c ≠ 0 := by
    unfold maxWronskianRatio; rw [← hE]; exact div_ne_zero hE0 (pow_ne_zero _ hT0Impl)
  have hep : logLeNatAbs (maxWronskianRatio D w c) = logLeNatAbs E - 2 * logLeNatAbs (maxCoordinateValuation w c) := by
    unfold maxWronskianRatio
    rw [← hE, subIdentity_194 hE0 (pow_ne_zero _ hT0Impl), powEqMul_76 hT0Impl]
    push_cast; ring
  have hNonnegativeNeDivNeZero : pairedWronskianRatio D w c ≠ 0 := by
    unfold pairedWronskianRatio; exact div_ne_zero (maxNeZero_2 (hvImpl hp)) (pow_ne_zero _ hT0Impl)
  have hnn : logLeNatAbs (pairedWronskianRatio D w c) =
      max (logLeNatAbs (w (coordinateWronskian D c 0 1))) (logLeNatAbs (w (coordinateWronskian D c 2 3))) - 2 * logLeNatAbs (maxCoordinateValuation w c) := by
    unfold pairedWronskianRatio
    rw [subIdentity_194 (maxNeZero_2 (hvImpl hp)) (pow_ne_zero _ hT0Impl),
      maxIdentity_272 (hvImpl hp) (hvImpl hp'), powEqMul_76 hT0Impl]
    push_cast; ring
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := by unfold eighthPowerGapRatio; exact div_ne_zero (hvImpl hbe) (pow_ne_zero _ hT0Impl)
  have hnb : logLeNatAbs (eighthPowerGapRatio w c) = logLeNatAbs (w (eighthPowerDifference c)) - 8 * logLeNatAbs (maxCoordinateValuation w c) := by
    unfold eighthPowerGapRatio
    rw [subIdentity_194 (hvImpl hbe) (pow_ne_zero _ hT0Impl), powEqMul_76 hT0Impl]
    push_cast; ring
  have hPrimrecSuccIdentity_35 : primrecSucc (eighthPowerGapRatio w c) = 0 := by
    unfold eighthPowerGapRatio
    exact primrecSuccEqZero_165 (hvImpl hbe) (pow_ne_zero _ hT0Impl) (subgroupZMod_3 _)
      (primrecSuccEqZero_41 hT0Impl isOpenInProof_32 _)
  have hScNeZero : smallerPairValuationRatio w c ≠ 0 := by
    unfold smallerPairValuationRatio; exact div_ne_zero (minNeZero hM0Impl inlInr) hT0Impl
  have hPrimrecSuccIdentity_15 : primrecSucc (smallerPairValuationRatio w c) = 0 := by
    unfold smallerPairValuationRatio
    exact primrecSuccEqZero_165 (minNeZero hM0Impl inlInr) hT0Impl
      (primrecSuccEqZero_59 hOrderOfEqP hNo) isOpenInProof_32
  have hscImpl : logLeNatAbs (smallerPairValuationRatio w c) = min (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
      (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) - logLeNatAbs (maxCoordinateValuation w c) := by
    unfold smallerPairValuationRatio
    rw [subIdentity_194 (minNeZero hM0Impl inlInr) hT0Impl,
      minIdentity_10 hM0Impl inlInr, hMaxIdentity_50, hMaxIdentity_49]
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by unfold firstPairValuationRatio; exact div_ne_zero hM0Impl hT0Impl
  have hPrimrecSuccEqUnfold : primrecSucc (firstPairValuationRatio w c) = 0 := by unfold firstPairValuationRatio; exact primrecSuccEqZero_165 hM0Impl hT0Impl hOrderOfEqP isOpenInProof_32
  have hMaxIdentity_59 : logLeNatAbs (firstPairValuationRatio w c) = max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))) - logLeNatAbs (maxCoordinateValuation w c) := by
    unfold firstPairValuationRatio; rw [subIdentity_194 hM0Impl hT0Impl, hMaxIdentity_50]
  have hem : logLeNatAbs (firstPairValuationRatio w c) = logLeNatAbs (smallerPairValuationRatio w c) := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with h
    · have h1 := uIdentityNegInjLt hEmNeZero one_ne_zero (by rw [hPrimrecSuccEqUnfold, primrecSuccEqZero_164]) h
      rw [valueEqZero_1304, hMaxIdentity_59, hMaxIdentity_39] at h1
      rw [hMaxIdentity_59, hscImpl, hMaxIdentity_39]
      rcases le_total (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
        (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ firstPairValuationRatio w c := not_lt.1 h
      have h1Impl := uIdentityWithZeroLe one_ne_zero hEmNeZero h1
      rw [valueEqZero_1304, hMaxIdentity_59, hMaxIdentity_39] at h1Impl
      have hSingleIdentityDivisibility : firstPairValuationRatio w (existsFrameFlat c) = max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c := by
        unfold firstPairValuationRatio; rw [maxIdentityMaxCommEq_3]; rfl
      have h3 := congrArg logLeNatAbs (hR.1)
      rw [hSingleIdentityDivisibility, valueEqZero_1304, subIdentity_194 inlInr hT0Impl, hMaxIdentity_49, hMaxIdentity_39] at h3
      rw [hMaxIdentity_59, hscImpl, hMaxIdentity_39]
      have hAB : max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))) ≤ max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3))) := by
        have := le_max_left (max (logLeNatAbs (w (c 0))) (logLeNatAbs (w (c 1))))
          (max (logLeNatAbs (w (c 2))) (logLeNatAbs (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have hClosedBallMembership : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have hle1 : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
  have hle2 : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← hz]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
  have i1Impl := uIdentityWithZeroLe (pow_ne_zero 2 (mul_ne_zero hNonnegativeNeDivNeZero hValueNeZero_27)) hClosedBallMembership hle1
  rw [powEqMul_76 (mul_ne_zero hNonnegativeNeDivNeZero hValueNeZero_27), powEqMul_76 hX,
    mulEqAdd_118 hNonnegativeNeDivNeZero hValueNeZero_27, hnn, hep] at i1Impl
  have hOneBound_37 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact hvImpl (pow_ne_zero _ h2)
  have hByIdentity_819 : logLeNatAbs (w 2) < 0 := by
    have := uIdentityNegInjLt (hvImpl h2) one_ne_zero (by rw [subgroupZMod_3, primrecSuccEqZero_164]) hw2Impl
    rwa [valueEqZero_1304] at this
  have hMulIdentity_360 : logLeNatAbs (w 4) = 2 * logLeNatAbs (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, powEqMul_116 w h2]; push_cast; ring
  have hq0Impl : w 4 * firstPairValuationRatio w c ^ 8 ≠ 0 := mul_ne_zero hOneBound_37 (pow_ne_zero _ hEmNeZero)
  have hI' := uIdentityNegInjLt hNbNonneg (pow_ne_zero 8 hScNeZero)
    (by rw [hPrimrecSuccIdentity_35, primrecSuccEqZero_41 hScNeZero hPrimrecSuccIdentity_15]) hI
  rw [powEqMul_76 hScNeZero] at hI'
  push_cast at hI'
  have hmxImpl : logLeNatAbs (max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8)) < 8 * logLeNatAbs (smallerPairValuationRatio w c) := by
    rw [maxIdentity_272 hNbNonneg hq0Impl, mulEqAdd_118 hOneBound_37 (pow_ne_zero _ hEmNeZero),
      powEqMul_76 hEmNeZero, hem, hMulIdentity_360]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : weightedWronskianRatio D w c ≠ 0 := by
    unfold weightedWronskianRatio
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
      (mul_ne_zero (pow_ne_zero _ hEmNeZero) (maxNeZero_2 hNbNonneg))
  have i2Impl := uIdentityWithZeroLe hp0 hClosedBallMembership hle2
  unfold weightedWronskianRatio at i2Impl
  rw [subIdentity_194 (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
      (mul_ne_zero (pow_ne_zero _ hEmNeZero) (maxNeZero_2 hNbNonneg)),
    mulEqAdd_118 (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg),
    mulEqAdd_118 (pow_ne_zero _ hEmNeZero) (maxNeZero_2 hNbNonneg),
    powEqMul_76 hValueNeZero_27, powEqMul_76 hNbNonneg, powEqMul_76 hEmNeZero,
    powEqMul_76 hX, hem, hep, hnb] at i2Impl
  rw [hscImpl] at hmxImpl hI'
  rw [hscImpl] at i2Impl
  rw [hnb] at hI'
  push_cast at i1Impl i2Impl
  refine ⟨E, hE0, hEle, by linarith, by linarith, by linarith⟩

theorem subLtX_3 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hI : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8) (d : S.Dir) :
    S.w d (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have arithmeticLevelSeven_35 : SubMatrixRelEqCases D b := by
    rw [hb]; exact (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' ha (i, false)).1
  obtain ⟨heq, hNeInProof, hoff, dirInProof_11⟩ := arithmeticLevelSeven_35
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := htop.1.2.1
  have hvImpl : ∀ {x : F}, x ≠ 0 → S.finsuppStrictBound x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have subgroupZMod_3 := S.hPrimrecSuccEqZero
  have hByIdentity_819 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := uIdentityNegInjLt (hvImpl h2) one_ne_zero (by rw [subgroupZMod_3, primrecSuccEqZero_164]) hw2Impl
    rwa [valueEqZero_1304] at this
  have hcomImpl : ∃ E : Γ, E ≠ 0 ∧ S.finsuppStrictBound (coordinateWronskian D b 3 1) ≤ E ∧
      max (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3))) + logLeNatAbs E - 4 * logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound b) ≤
        logLeNatAbs X ∧
      2 * logLeNatAbs E + logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) - 6 * logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound b) -
        6 * min (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
          (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3)))) < logLeNatAbs X ∧
      logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) < 8 * min (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
               (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3)))) := by
    obtain ⟨s, hRs, hZs, -⟩ := hfull.1
    cases s
    · obtain ⟨E, hE0, hEle, c1, c2, c3Impl⟩ := eNeMax D S.finsuppStrictBound S.δ0 b X subgroupZMod_3 h2 hw2Impl hNeInProof hbe
        (dirInProof_11 0 1 (by decide)) (dirInProof_11 2 3 (by decide)) hX hRs hZs hI
      exact ⟨E, hE0, hEle 3 1, c1, c2, c3Impl⟩
    · have hEquivPermIdentity_11 : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have hSymbol_21 : eighthPowerGapRatio S.finsuppStrictBound (existsFrameFlat b) = eighthPowerGapRatio S.finsuppStrictBound b := by
        unfold eighthPowerGapRatio; rw [hEquivPermIdentity_11, maxIdentityMaxCommEq_3]
      have hSymbol_47 : smallerPairValuationRatio S.finsuppStrictBound (existsFrameFlat b) = smallerPairValuationRatio S.finsuppStrictBound b := by
        unfold smallerPairValuationRatio; rw [maxIdentityMaxCommEq_3, min_comm]; rfl
      obtain ⟨E, hE0, hEle, c1, c2, c3Impl⟩ := eNeMax D S.finsuppStrictBound S.δ0 (existsFrameFlat b) X subgroupZMod_3 h2
        hw2Impl (fun j => by fin_cases j <;> exact hNeInProof _) (hEquivPermIdentity_11 ▸ hbe)
        (dirInProof_11 2 3 (by decide)) (dirInProof_11 0 1 (by decide)) hX hRs hZs
        (by rw [hSymbol_21, hSymbol_47]; exact hI)
      have e1 : max (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat b) 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat b) 2 3))) =
          max (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3))) := max_comm _ _
      have e2 : min (max (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 0))) (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 1))))
          (max (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 2))) (logLeNatAbs (S.finsuppStrictBound (existsFrameFlat b 3)))) =
          min (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
            (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3)))) := min_comm _ _
      rw [e1, maxIdentityMaxCommEq_3] at c1
      rw [e2, maxIdentityMaxCommEq_3, hEquivPermIdentity_11] at c2
      rw [e2, hEquivPermIdentity_11] at c3Impl
      exact ⟨E, hE0, hEle 1 3, c1, c2, c3Impl⟩
  obtain ⟨E, hE0, hSymbol_67, c1, c2, c3Impl⟩ := hcomImpl
  have hAddMemL : logLeNatAbs (S.finsuppStrictBound (b 0)) = logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.finsuppStrictBound (b 0 ^ 8) < S.finsuppStrictBound (b 1 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 0))) (hvImpl (pow_ne_zero _ (hNeInProof 1)))
          (by rw [powEqMul_116 _ (hNeInProof 0), powEqMul_116 _ (hNeInProof 1)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 1)] at e
      push_cast at e
      have hm := min_le_left (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_right hlt.le
      have : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) = 8 * logLeNatAbs (S.finsuppStrictBound (b 1)) := e
      linarith
    · have hw : S.finsuppStrictBound (b 1 ^ 8) < S.finsuppStrictBound (b 0 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 1))) (hvImpl (pow_ne_zero _ (hNeInProof 0)))
          (by rw [powEqMul_116 _ (hNeInProof 0), powEqMul_116 _ (hNeInProof 1)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 0)] at e
      push_cast at e
      have hm := min_le_left (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_left hlt.le
      have : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) = 8 * logLeNatAbs (S.finsuppStrictBound (b 0)) := e
      linarith
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have hSymbol_43 : logLeNatAbs (S.finsuppStrictBound (b 2)) = logLeNatAbs (S.finsuppStrictBound (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.finsuppStrictBound (b 2 ^ 8) < S.finsuppStrictBound (b 3 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 2))) (hvImpl (pow_ne_zero _ (hNeInProof 3)))
          (by rw [powEqMul_116 _ (hNeInProof 2), powEqMul_116 _ (hNeInProof 3)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 3), ← hPowEqLtOfLeOfNe] at e
      push_cast at e
      have hm := min_le_right (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_right hlt.le
      linarith
    · have hw : S.finsuppStrictBound (b 3 ^ 8) < S.finsuppStrictBound (b 2 ^ 8) :=
        uIdentityWithZeroLt (hvImpl (pow_ne_zero _ (hNeInProof 3))) (hvImpl (pow_ne_zero _ (hNeInProof 2)))
          (by rw [powEqMul_116 _ (hNeInProof 2), powEqMul_116 _ (hNeInProof 3)]; push_cast
              linarith)
      have e := congrArg logLeNatAbs (Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound hw)
      rw [powEqMul_116 _ (hNeInProof 2), ← hPowEqLtOfLeOfNe] at e
      push_cast at e
      have hm := min_le_right (max (logLeNatAbs (S.finsuppStrictBound (b 0))) (logLeNatAbs (S.finsuppStrictBound (b 1))))
        (max (logLeNatAbs (S.finsuppStrictBound (b 2))) (logLeNatAbs (S.finsuppStrictBound (b 3))))
      have hmxImpl := max_eq_left hlt.le
      linarith
  have hτ : logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound b) = max (logLeNatAbs (S.finsuppStrictBound (b 1))) (logLeNatAbs (S.finsuppStrictBound (b 3))) := by
    rw [maxIdentity_121, maxIdentity_272 (maxNeZero_2 (hvImpl (hNeInProof 0)))
      (maxNeZero_2 (hvImpl (hNeInProof 2))), maxIdentity_272 (hvImpl (hNeInProof 0)) (hvImpl (hNeInProof 1)),
      maxIdentity_272 (hvImpl (hNeInProof 2)) (hvImpl (hNeInProof 3)), hAddMemL, hSymbol_43, max_self, max_self]
  rw [hAddMemL, hSymbol_43, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (logLeNatAbs (S.finsuppStrictBound (b 1))) (logLeNatAbs (S.finsuppStrictBound (b 3)))
  have hε : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) ≤ logLeNatAbs E :=
    uIdentityWithZeroLe (hvImpl (dirInProof_11 3 1 (by decide))) hE0 hSymbol_67
  have hPowBound_93 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)) = logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 2)) := by
    rw [show coordinateWronskian D b 2 3 = -coordinateWronskian D b 3 2 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hEvalDistinct_3 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 1 0)) = logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1)) := by
    rw [show coordinateWronskian D b 1 0 = -coordinateWronskian D b 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hLamNonneg_2 : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (dirInProof_11 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hlam : logLeNatAbs (S.finsuppStrictBound (lam D b)) =
      logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) - logLeNatAbs (S.finsuppStrictBound (b 1)) - logLeNatAbs (S.finsuppStrictBound (b 3)) := by
    unfold lam
    rw [subIdentity_241 _ (dirInProof_11 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3)),
      mulEqAdd_108 _ (hNeInProof 1) (hNeInProof 3)]
    ring
  have hm1 := le_max_left (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)))
  have hm2Impl := le_max_right (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 0 1))) (logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)))
  have hb0Impl := hNeInProof 0
  have hb1 := hNeInProof 1
  have hb2 := hNeInProof 2
  have coeffInProof_53 := hNeInProof 3
  have hSymbol_8 := dirInProof_11 3 1 (by decide)
  have hCase_4 := dirInProof_11 3 2 (by decide)
  have hSymbol_23 := dirInProof_11 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.finsuppStrictBound (S.δ d x - S.δ0 x - φ * D x) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ coeffInProof_53)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 coeffInProof_53
  have hdiff : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b =
      eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8)) /
          (eighthPowerDifference b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8))) := by
    have e : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b = eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold equivPermLam_2; ring
    rw [e, symbolEqMul_10 D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have hmainImpl : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hg (he _)) ?_
      rw [lamIdentity_110 D b hb1 coeffInProof_53]
      apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53])) hX
      simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53]) only [mulEqAdd_108,
        subIdentity_241, powEqMul_116]
      push_cast
      linarith
    · rcases le_total (logLeNatAbs (S.finsuppStrictBound (b 3))) (logLeNatAbs (S.finsuppStrictBound (b 1))) with hle | hle
      · have hMaxEqLeftIdentity_2 := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [equivPermIdentity_47 D b coeffInProof_53 heq hbe]
        refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hh (he _)) ?_
        apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb2, hCase_4])) hX
        simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb2, hCase_4]) only [mulEqAdd_108,
          subIdentity_241, powEqMul_116]
        push_cast
        linarith
      · have hMaxEqLeftIdentity_2 := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [equivPermIdentity_30 D b hb1 coeffInProof_53 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hh (he _)) ?_
          apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb0Impl, hSymbol_23])) hX
          simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hb0Impl, hSymbol_23]) only
            [mulEqAdd_108, subIdentity_241, powEqMul_116]
          push_cast
          linarith
        · refine lt_of_le_of_lt (mulBoundInProof_351 _ _ _ _ _ hh (he _)) ?_
          apply uIdentityWithZeroLt (hvImpl (by simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hSymbol_8])) hX
          simp (disch := simp [hbe, hLamNonneg_2, h2, hb1, coeffInProof_53, hSymbol_8]) only
            [mulEqAdd_108, subIdentity_241, powEqMul_116]
          push_cast
          linarith
  by_cases hd0Impl : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b = 0
  · rw [hd0Impl, map_zero]; exact zero_lt_iff.2 hX
  · apply uIdentityWithZeroLt ((Valuation.ne_zero_iff _).2 hd0Impl) hX
    rw [S.size]
    exact uIdentityNegInjLt (hvImpl hd0Impl) hX (by rw [subgroupZMod_3, hPrimrecSuccEqZero_3]) hmainImpl

theorem ofLexIdentity_5 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold logLeNatAbs
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqOfLex_2 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem mulEqAdd_146 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, ofLexIdentity_5, ofLexIdentity_5, ofLexIdentity_5, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem withZeroNeZeroIffExistsEq_3 {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, ofLexIdentity_5, ofLexIdentity_5, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem subIdentity_263 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  rw [div_eq_mul_inv, mulEqAdd_146 hx (inv_ne_zero hy), withZeroNeZeroIffExistsEq_3 hy]; ring

theorem powEqMul_97 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, ofLexIdentity_5]; simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_146 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem withZeroNeZeroIffExistsLe_6 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_5, ofLexIdentity_5]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem xLtY_8 {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_5, ofLexIdentity_5] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem withZeroNeZeroIffExistsLt_15 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [ofLexIdentity_5, ofLexIdentity_5]
  rw [primrecSuccEqOfLex_2, primrecSuccEqOfLex_2] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem mulBoundInProof_375 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem mulOneValuationLe_3 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem powBoundInProof_1236 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using mulOneValuationLe_3 ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (mulBoundInProof_375 ap (pow_ne_zero _ hh) hh) ih

theorem symbolEqPow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (hH1NeZero : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have lamInProof_79 : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst lamInProof_79
  field_simp
  ring

theorem subLeMax_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : eighthPowerDifference b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (equivPermLam_2 D δ (existsFrameFlat b) - equivPermLam_2 D δ b) ≤
      max (w (eighthPowerDifference b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (eighthPowerDifference b * lam D b * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have b1Impl := hb 1
  have b3Impl := hb 3
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have hLamLeA : lam D (existsFrameFlat b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : eighthPowerDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ b3Impl)
  have hH1NeZero : b 1 / b 3 ≠ 0 := div_ne_zero b1Impl b3Impl
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero b3Impl b1Impl
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : eighthPowerDifference b / b 1 ^ 8 = eighthPowerDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : equivPermLam_2 D δ (existsFrameFlat b) = eighthPowerDifference b * (-lam D b) *
      symbol D δ (eighthPowerDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show eighthPowerDifference (existsFrameFlat b) * lam D (existsFrameFlat b) * symbol D δ (eighthPowerDifference (existsFrameFlat b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [hEquivPermIdentity_4, hLamLeA, hg2]
  have eB : equivPermLam_2 D δ b = eighthPowerDifference b * lam D b * symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : equivPermLam_2 D δ (existsFrameFlat b) - equivPermLam_2 D δ b = -(eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (eighthPowerDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, symbolEqPow_2 D δ hg1 hH1NeZero h2n hm]
  set g1 := eighthPowerDifference b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := eighthPowerDifference b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set T2Impl := eighthPowerDifference b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact mulBoundInProof_375 ap h2n hH1NeZero)
      (mulOneValuationLe_3 ap)
  have he2Impl : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact mulBoundInProof_375 ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact powBoundInProof_1236 ap h2n 8)
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - T2Impl * (e1 / 2)) := by
    simp only [T1, T2Impl]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he2Impl)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem equivPermIdentity_24 {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem valueEqZero_1187 : logLeNatAbs (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, ofLexIdentity_5]; simp

theorem mulEqAdd_77 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : logLeNatAbs (w (g * h)) = logLeNatAbs (w g) + logLeNatAbs (w h) := by
  rw [map_mul]
  exact mulEqAdd_146 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem subIdentity_304 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : logLeNatAbs (w (g / h)) = logLeNatAbs (w g) - logLeNatAbs (w h) := by
  rw [map_div₀]
  exact subIdentity_263 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem powEqMul_100 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : logLeNatAbs (w (g ^ n)) = n * logLeNatAbs (w g) := by
  rw [map_pow]
  exact powEqMul_97 ((Valuation.ne_zero_iff _).2 hg) n

theorem maxIdentity_255 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem valuationNeZeroIffLt_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h :=
  xLtY_8 ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact withZeroNeZeroIffExistsLt_15 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt)

theorem maxInProof_108 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → firstPairValuationRatio w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → firstPairValuationRatio w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold firstPairValuationRatio
  rw [maxIdentity_255]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem subLtX_2 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hI : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8) (d : S.Dir) (hd : ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat b)) :
    S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 : SubMatrixRelEqCases D b := by
    have h := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) S.small S.subgroupEquivIdentity hz' ha (i, false)).1
    rw [hb]; simpa [subMemSubmodule, resultantIffRoots] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have hbnImpl := aevalElim_16.ne
  have heq := aevalElim_16.eq
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.2 aevalElim_16.off.1
  have hClosedBallMembership : X ≠ 0 := htop.1.1
  have hNeInProof : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have hbbImpl : existsFrameFlat (existsFrameFlat b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound b < 1
  · exfalso
    have h1 : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) < max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) := by
      by_contra hc
      rw [(maxInProof_108 S.finsuppStrictBound b (hbnImpl 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have hd1Impl : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (valuationNeZeroIffLt_6 S d (hbnImpl 0) (hbnImpl 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (valuationNeZeroIffLt_6 S d (hbnImpl 1) (hbnImpl 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (valuationNeZeroIffLt_6 S d (hbnImpl 0) (hbnImpl 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (valuationNeZeroIffLt_6 S d (hbnImpl 1) (hbnImpl 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : firstPairValuationRatio (S.w d) (existsFrameFlat b) = 1 := (maxInProof_108 (S.w d) (existsFrameFlat b) (hbnImpl 2)).2 hd1Impl.le
    have hB : firstPairValuationRatio (S.w d) b < 1 := (maxInProof_108 (S.w d) b (hbnImpl 0)).1 hd1Impl
    unfold ToMultisetCondition at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), hbbImpl] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have hFinrankIdentity_31 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → logLeNatAbs γ ≤ logLeNatAbs X := by
    intro γ hγ h
    have h' := withZeroNeZeroIffExistsLe_6 (pow_ne_zero 2 hγ) (pow_ne_zero 2 hClosedBallMembership) h
    rw [powEqMul_97 hγ, powEqMul_97 hClosedBallMembership] at h'
    push_cast at h'; linarith
  have hMaxEqBy_31 : max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ≤ max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) := by
    by_contra hc; exact hem ((maxInProof_108 S.finsuppStrictBound b (hbnImpl 0)).1 (not_le.1 hc))
  have hnA : maxCoordinateValuation S.finsuppStrictBound b = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) := by
    rw [maxIdentity_255, max_eq_left hMaxEqBy_31]
  have hMaxIdentity_26 : 0 < max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof (hbnImpl 0))) (le_max_left _ _)
  have hEquivPermEqMapDiv : S.finsuppStrictBound (eighthPowerDifference b) < max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ^ 8 := by
    have h := hI
    unfold eighthPowerGapRatio smallerPairValuationRatio at h
    rw [hnA, min_eq_right hMaxEqBy_31, div_pow, div_lt_div_iff_of_pos_right (pow_pos hMaxIdentity_26 8)] at h
    exact h
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have h23 : S.finsuppStrictBound (b 2) = S.finsuppStrictBound (b 3) := by
    rcases lt_trichotomy (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h | h | h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 3) ^ 8 := by
        rw [hPowEqLtOfLeOfNe, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hEquivPermEqMapDiv; exact lt_irrefl _ hEquivPermEqMapDiv
    · exact h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 2) ^ 8 := by
        rw [hPowEqLtOfLeOfNe, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hEquivPermEqMapDiv; exact lt_irrefl _ hEquivPermEqMapDiv
  have h01Impl : S.finsuppStrictBound (b 0) = S.finsuppStrictBound (b 1) := by
    have hgeImpl : max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ^ 8 ≤ max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le hMaxEqBy_31 8
    rcases lt_trichotomy (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h | h | h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 1) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at hgeImpl; exact lt_irrefl _ (lt_of_lt_of_le hEquivPermEqMapDiv hgeImpl)
    · exact h
    · exfalso
      have e : S.finsuppStrictBound (eighthPowerDifference b) = S.finsuppStrictBound (b 0) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at hgeImpl; exact lt_irrefl _ (lt_of_lt_of_le hEquivPermEqMapDiv hgeImpl)
  rw [h01Impl, max_self] at hnA hMaxEqBy_31
  rw [h23, max_self] at hMaxEqBy_31 hEquivPermEqMapDiv
  have hSymbol_15 : coordinateWronskian D b 3 1 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 1 (by decide)
  have hSymbol_7 : coordinateWronskian D b 2 3 ≠ 0 := aevalElim_16.atTopAlgebraMap 2 3 (by decide)
  have hSymbol_26 : coordinateWronskian D b 3 2 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 2 (by decide)
  have hm : logLeNatAbs (S.finsuppStrictBound (b 3)) ≤ logLeNatAbs (S.finsuppStrictBound (b 1)) :=
    withZeroNeZeroIffExistsLe_6 (hNeInProof (hbnImpl 3)) (hNeInProof (hbnImpl 1)) hMaxEqBy_31
  have hβ : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) < 8 * logLeNatAbs (S.finsuppStrictBound (b 3)) := by
    rw [← map_pow] at hEquivPermEqMapDiv
    have h := withZeroNeZeroIffExistsLt_15 (hNeInProof hbe) (hNeInProof (pow_ne_zero 8 (hbnImpl 3)))
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hEquivPermEqMapDiv
    rw [powEqMul_100 _ (hbnImpl 3)] at h
    push_cast at h; exact h
  have finsuppSingle_53 : ∀ n : ℕ, n ≠ 0 → logLeNatAbs (S.finsuppStrictBound (2 ^ n)) < 0 := by
    intro n hn
    have h : S.finsuppStrictBound (2 ^ n) < S.finsuppStrictBound 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := withZeroNeZeroIffExistsLt_15 (hNeInProof (pow_ne_zero n htwo)) (hNeInProof one_ne_zero)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
    rwa [map_one, valueEqZero_1187] at h'
  have logLeMul : logLeNatAbs (S.finsuppStrictBound 4) < 0 := by have := finsuppSingle_53 2 (by norm_num); norm_num at this; exact this
  have argumentInProof_5 : logLeNatAbs (S.finsuppStrictBound 8) < 0 := by have := finsuppSingle_53 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := hfull.1
  have hN : S.finsuppStrictBound (b 1) ≠ 0 := hNeInProof (hbnImpl 1)
  have hM : S.finsuppStrictBound (b 3) ≠ 0 := hNeInProof (hbnImpl 3)
  have hCardBound_12 : maxCoordinateValuation S.finsuppStrictBound (resultantIffRoots s b) = S.finsuppStrictBound (b 1) ∧
      firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) = S.finsuppStrictBound (b 3) / S.finsuppStrictBound (b 1) ∧
      eighthPowerGapRatio S.finsuppStrictBound (resultantIffRoots s b) = S.finsuppStrictBound (eighthPowerDifference b) / S.finsuppStrictBound (b 1) ^ 8 ∧
      S.finsuppStrictBound (coordinateWronskian D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D (resultantIffRoots s b) q.1 q.2)) ∧
      S.finsuppStrictBound (coordinateWronskian D b 2 3) ≤ max (S.finsuppStrictBound (coordinateWronskian D (resultantIffRoots s b) 0 1)) (S.finsuppStrictBound (coordinateWronskian D (resultantIffRoots s b) 2 3)) := by
    cases s
    · rw [show resultantIffRoots false b = b from rfl] at hs ⊢
      have hMN : S.finsuppStrictBound (b 3) = S.finsuppStrictBound (b 1) := by
        unfold ToMultisetCondition at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold firstPairValuationRatio at h
        rw [maxIdentity_255] at h
        change max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) / max (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)))
          (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) = 1 at h
        rw [h23, h01Impl, max_self, max_self, max_eq_right hMaxEqBy_31] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold firstPairValuationRatio; rw [hnA, h01Impl, max_self, hMN]
      · unfold eighthPowerGapRatio; rw [hnA]
    · rw [show resultantIffRoots true b = existsFrameFlat b from rfl] at hs ⊢
      have hA : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat b) = S.finsuppStrictBound (b 1) := by
        rw [maxIdentity_255]
        change max (max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3))) (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) = _
        rw [h23, h01Impl, max_self, max_self, max_eq_right hMaxEqBy_31]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold firstPairValuationRatio; rw [hA]
        change max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) / _ = _
        rw [h23, max_self]
      · unfold eighthPowerGapRatio; rw [hA, equivPermIdentity_24 b heq]
  obtain ⟨hCNotMemAdjoin, hSymbol_69, hSymbol_65, hSymbol_76, hSumEqFinsumNonneg⟩ := hCardBound_12
  set c := resultantIffRoots s b
  set univSup_27 := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  set nonUnitalSubalgebra := max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3))
  have hLtOfLtOfLeDistinct_4 : univSup_27 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof hSymbol_15)) hSymbol_76)
  have hNN : nonUnitalSubalgebra ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hNeInProof hSymbol_7)) hSumEqFinsumNonneg)
  have hep : maxWronskianRatio D S.finsuppStrictBound c = univSup_27 / S.finsuppStrictBound (b 1) ^ 2 := by unfold maxWronskianRatio; rw [hCNotMemAdjoin]
  have hnn : pairedWronskianRatio D S.finsuppStrictBound c = nonUnitalSubalgebra / S.finsuppStrictBound (b 1) ^ 2 := by unfold pairedWronskianRatio; rw [hCNotMemAdjoin]
  have hSymbol_48 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) ≤ logLeNatAbs univSup_27 := withZeroNeZeroIffExistsLe_6 (hNeInProof hSymbol_15) hLtOfLtOfLeDistinct_4 hSymbol_76
  have hSymbol_34 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)) ≤ logLeNatAbs nonUnitalSubalgebra := withZeroNeZeroIffExistsLe_6 (hNeInProof hSymbol_7) hNN hSumEqFinsumNonneg
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := by rw [hep]; exact div_ne_zero hLtOfLtOfLeDistinct_4 (pow_ne_zero _ hN)
  have hNonnegativeNeDivNeZero : pairedWronskianRatio D S.finsuppStrictBound c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c ≠ 0 := by rw [hSymbol_65]; exact div_ne_zero (hNeInProof hbe) (pow_ne_zero _ hN)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by rw [hSymbol_69]; exact div_ne_zero hM hN
  have powBoundInProof_305 : logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound c) = logLeNatAbs univSup_27 - 2 * logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hep, subIdentity_263 hLtOfLtOfLeDistinct_4 (pow_ne_zero _ hN), powEqMul_97 hN]; push_cast; ring
  have hLint_4 : logLeNatAbs (pairedWronskianRatio D S.finsuppStrictBound c) = logLeNatAbs nonUnitalSubalgebra - 2 * logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hnn, subIdentity_263 hNN (pow_ne_zero _ hN), powEqMul_97 hN]; push_cast; ring
  have hFinrankEqBBound : logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound c) = logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) - 8 * logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hSymbol_65, subIdentity_263 (hNeInProof hbe) (pow_ne_zero _ hN), powEqMul_97 hN]
    push_cast; ring
  have lem : logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound c) = logLeNatAbs (S.finsuppStrictBound (b 3)) - logLeNatAbs (S.finsuppStrictBound (b 1)) := by
    rw [hSymbol_69, subIdentity_263 hM hN]
  have hMaxEqDivNonneg : max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hNbNonneg) (le_max_left _ _))
  have hMaxStrictBound : logLeNatAbs (max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8)) <
      8 * (logLeNatAbs (S.finsuppStrictBound (b 3)) - logLeNatAbs (S.finsuppStrictBound (b 1))) := by
    rcases max_choice (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) with h | h <;> rw [h]
    · rw [hFinrankEqBBound]; linarith
    · have h4 : S.finsuppStrictBound 4 ≠ 0 := hNeInProof (by norm_num)
      rw [mulEqAdd_146 h4 (pow_ne_zero _ hEmNeZero), powEqMul_97 hEmNeZero, lem]
      push_cast; linarith
  have hpos : weightedWronskianRatio D S.finsuppStrictBound c ≤ X ^ 2 := by
    rw [← hz2]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
  have hNonnegativeEqSqLe : (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : maxWronskianRatio D S.finsuppStrictBound c ^ 4 * eighthPowerGapRatio S.finsuppStrictBound c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg)
  have hp2 : firstPairValuationRatio S.finsuppStrictBound c ^ 4 * max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hEmNeZero) hMaxEqDivNonneg
  have hLogEqLogPos_2 : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound c) ≤ 2 * logLeNatAbs X := by
    have hp0 : weightedWronskianRatio D S.finsuppStrictBound c ≠ 0 := by unfold weightedWronskianRatio; exact div_ne_zero hp1 hp2
    have h := withZeroNeZeroIffExistsLe_6 hp0 (pow_ne_zero 2 hClosedBallMembership) hpos
    rw [powEqMul_97 hClosedBallMembership] at h; push_cast at h; exact h
  have hAddIdentity_252 : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound c) = 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound c) + 2 * logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound c) -
      (4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound c) + logLeNatAbs (max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8))) := by
    unfold weightedWronskianRatio
    rw [subIdentity_263 hp1 hp2,
      mulEqAdd_146 (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg),
      mulEqAdd_146 (pow_ne_zero _ hEmNeZero) hMaxEqDivNonneg, powEqMul_97 hValueNeZero_27,
      powEqMul_97 hNbNonneg, powEqMul_97 hEmNeZero]
    push_cast; ring
  have hNonnegativeEqBy_5 : logLeNatAbs (pairedWronskianRatio D S.finsuppStrictBound c) + logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound c) ≤ logLeNatAbs X := by
    have h := hFinrankIdentity_31 (mul_ne_zero hNonnegativeNeDivNeZero hValueNeZero_27) hNonnegativeEqSqLe
    rwa [mulEqAdd_146 hNonnegativeNeDivNeZero hValueNeZero_27] at h
  have hEquivPermIdentity_3 : eighthPowerDifference b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      eighthPowerDifference b * coordinateWronskian D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have b1Impl := hbnImpl 1
    have b3Impl := hbnImpl 3
    rw [Derivation.leibniz_div]
    unfold lam coordinateWronskian
    simp only [smul_eq_mul]
    field_simp
  have hEquivPermIdentity_5 : eighthPowerDifference b * lam D b * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * coordinateWronskian D b 3 1 * b 2 ^ 7 * coordinateWronskian D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have b1Impl := hbnImpl 1
    have b2Impl := hbnImpl 2
    have b3Impl := hbnImpl 3
    have hSubEqMvPolynomial : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := hPowEqLtOfLeOfNe ▸ hbe
    rw [hPowEqLtOfLeOfNe, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam coordinateWronskian
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hEquivPermIdentity_7 : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b * coordinateWronskian D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference b)) +
      2 * logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) - (6 * logLeNatAbs (S.finsuppStrictBound (b 1)) + 6 * logLeNatAbs (S.finsuppStrictBound (b 3))) := by
    rw [subIdentity_304 _ (mul_ne_zero hbe (pow_ne_zero _ hSymbol_15))
        (mul_ne_zero (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3))),
      mulEqAdd_77 _ hbe (pow_ne_zero _ hSymbol_15),
      mulEqAdd_77 _ (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3)),
      powEqMul_100 _ hSymbol_15, powEqMul_100 _ (hbnImpl 1), powEqMul_100 _ (hbnImpl 3)]
    push_cast; ring
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  have hPowIdentity_955 : logLeNatAbs (S.finsuppStrictBound (8 * coordinateWronskian D b 3 1 * b 2 ^ 7 * coordinateWronskian D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      logLeNatAbs (S.finsuppStrictBound 8) + logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 1)) + 7 * logLeNatAbs (S.finsuppStrictBound (b 2)) + logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 2)) -
        (5 * logLeNatAbs (S.finsuppStrictBound (b 1)) + 6 * logLeNatAbs (S.finsuppStrictBound (b 3))) := by
    rw [subIdentity_304 _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h8Impl hSymbol_15) (pow_ne_zero _ (hbnImpl 2))) hSymbol_26)
        (mul_ne_zero (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3))),
      mulEqAdd_77 _ (mul_ne_zero (mul_ne_zero h8Impl hSymbol_15) (pow_ne_zero _ (hbnImpl 2))) hSymbol_26,
      mulEqAdd_77 _ (mul_ne_zero h8Impl hSymbol_15) (pow_ne_zero _ (hbnImpl 2)),
      mulEqAdd_77 _ h8Impl hSymbol_15,
      mulEqAdd_77 _ (pow_ne_zero _ (hbnImpl 1)) (pow_ne_zero _ (hbnImpl 3)),
      powEqMul_100 _ (hbnImpl 2), powEqMul_100 _ (hbnImpl 1), powEqMul_100 _ (hbnImpl 3)]
    push_cast; ring
  have hSymbol_43 : logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 3 2)) = logLeNatAbs (S.finsuppStrictBound (coordinateWronskian D b 2 3)) := by
    rw [show coordinateWronskian D b 3 2 = -(coordinateWronskian D b 2 3) by unfold coordinateWronskian; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (subLeMax_18 D (S.ap d) b hbnImpl heq hbe htwo) (max_lt ?_ ?_)
  · refine xLtY_8 hClosedBallMembership ?_
    rw [S.size, hEquivPermIdentity_3, hEquivPermIdentity_7]
    rw [hAddIdentity_252, powBoundInProof_305, hFinrankEqBBound, lem] at hLogEqLogPos_2
    linarith
  · refine xLtY_8 hClosedBallMembership ?_
    rw [S.size, hEquivPermIdentity_5, hPowIdentity_955, h23, hSymbol_43]
    rw [hLint_4, powBoundInProof_305] at hNonnegativeEqBy_5
    linarith

theorem maxIdentity_71 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [maxCoordinateValuation, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem maxIdentityMatrixEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    eighthPowerGapRatio w (existsFrameFlat c) = eighthPowerGapRatio w c ∧ smallerPairValuationRatio w (existsFrameFlat c) = smallerPairValuationRatio w c := by
  have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
    rw [maxIdentity_71, maxIdentity_71]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [eighthPowerGapRatio, eighthPowerGapRatio, hA, hbe], ?_⟩
  rw [smallerPairValuationRatio, smallerPairValuationRatio, hA]
  simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem maxIdentityLeMaxOfLeLeftEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : ToMultisetCondition D w δ c) :
    smallerPairValuationRatio w c = firstPairValuationRatio w c := by
  have hA := maxIdentity_71 w c
  have h0 : maxCoordinateValuation w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ maxCoordinateValuation w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [smallerPairValuationRatio, firstPairValuationRatio, min_eq_left hle]
  unfold ToMultisetCondition at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
      rw [maxIdentity_71, hA]
      simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [firstPairValuationRatio, hA'] at h1
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem valueNeZero_578 {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, resultantIffRoots s c j ≠ 0 := by
  intro j
  cases s
  · simpa [resultantIffRoots] using hc j
  · fin_cases j <;> simp [resultantIffRoots, existsFrameFlat, hc]

theorem algebraMapEqPow_7 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hI : eighthPowerGapRatio S.finsuppStrictBound b < smallerPairValuationRatio S.finsuppStrictBound b ^ 8) :
    ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (equivPermLam_2 D (S.δ d) b) = X := by
  subst hb
  set b := evalEqZero_3 (algebraMap K F z) i a with hBEqMatrix
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 : SubMatrixRelEqCases D b := by
    have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) (by simpa using S.small) S.subgroupEquivIdentity hz' ha
      (i, false)).1
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hFullEqBy := hfull
  obtain ⟨⟨s, hs, -, -⟩, aMemB⟩ := hfull
  have h0 : S.finsuppStrictBound (equivPermLam_2 D S.δ0 b) = X := aMemB.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s' b) ∧
      xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' b) ∧
      S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s' b)) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' b) ∧
      (s' = true → S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := algebraMapInProof_140 hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have hscImpl := maxIdentityLeMaxOfLeLeftEq D (S.w d) (S.δ d) _ (valueNeZero_578 b aevalElim_16.ne s') hs'
      have hC' := powStrictBound_70 S b aevalElim_16.ne hI d
      have hns : eighthPowerGapRatio (S.w d) (resultantIffRoots s' b) = eighthPowerGapRatio (S.w d) b ∧
          smallerPairValuationRatio (S.w d) (resultantIffRoots s' b) = smallerPairValuationRatio (S.w d) b := by
        cases s'
        · simp [resultantIffRoots]
        · simpa [resultantIffRoots] using maxIdentityMatrixEq (S.w d) b aevalElim_16.eq
      have hlt : eighthPowerGapRatio (S.w d) (resultantIffRoots s' b) < firstPairValuationRatio (S.w d) (resultantIffRoots s' b) ^ 8 := by
        rw [← hscImpl, hns.1, hns.2]; exact hC'
      unfold maxNonnegative_3
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact subLtX_2 hR hC hT S a z X hz ha htop i b rfl hFullEqBy hI d
        (by simpa [resultantIffRoots] using hs')
  have hle : ∀ d, S.w d (equivPermLam_2 D S.δ0 b) ≤ S.finsuppStrictBound (equivPermLam_2 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have maxNonnegative_9 : maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans maxNonnegative_9)
    have hPowEqLtTwoPowSelf : S.w d (equivPermLam_2 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [resultantIffRoots] using hX
      · have e := hF rfl
        have hX' : S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat b)) ≤ X := by simpa [resultantIffRoots] using hX
        have : equivPermLam_2 D (S.δ d) b =
            equivPermLam_2 D (S.δ d) (existsFrameFlat b) - (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := subLtX_3 hR hC hT S a z X hz ha htop i b rfl hFullEqBy hI d
    have : equivPermLam_2 D S.δ0 b = equivPermLam_2 D (S.δ d) b - (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ hPowEqLtTwoPowSelf hE.le
  have hallImpl := valuationNeZeroIffEq_2 S (equivPermLam_2 D S.δ0 b) hle
  intro d
  have hd0Impl : S.w d (equivPermLam_2 D S.δ0 b) = X := (hallImpl d).trans h0
  have hE := subLtX_3 hR hC hT S a z X hz ha htop i b rfl hFullEqBy hI d
  have hb' : S.w d (equivPermLam_2 D (S.δ d) b) = X := by
    have : equivPermLam_2 D (S.δ d) b = (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) + equivPermLam_2 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hd0Impl]; exact hE)]
    exact hd0Impl
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s' b)) = X := by
    cases s'
    · simpa [resultantIffRoots] using hb'
    · have e := hF rfl
      have : equivPermLam_2 D (S.δ d) (existsFrameFlat b) =
          (equivPermLam_2 D (S.δ d) (existsFrameFlat b) - equivPermLam_2 D (S.δ d) b) + equivPermLam_2 D (S.δ d) b := by ring
      simp only [resultantIffRoots, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem maxIdentity_203 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [maxCoordinateValuation, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem maxIdentityMaxCommEq_5 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat x) = maxCoordinateValuation w x := by
  rw [maxIdentity_203, maxIdentity_203]
  simp [existsFrameFlat]
  exact max_comm _ _

theorem xIdentity_143 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i; fin_cases i <;> rfl

theorem univBound_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, existsFrameFlat y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [coordinateWronskian, hy]

theorem unfoldLeAntisymmEq_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat x) = maxWronskianRatio D w x := by
  unfold maxWronskianRatio
  rw [maxIdentityMaxCommEq_5]
  congr 1
  refine le_antisymm (univBound_14 D w x) ?_
  have h := univBound_14 D w (existsFrameFlat x)
  rwa [xIdentity_143] at h

theorem nonnegativeIdentity_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat x) = pairedWronskianRatio D w x := by
  unfold pairedWronskianRatio
  rw [maxIdentityMaxCommEq_5]
  simp [coordinateWronskian, existsFrameFlat, max_comm]

theorem unfoldMinCommEq {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    smallerPairValuationRatio w (existsFrameFlat x) = smallerPairValuationRatio w x := by
  unfold smallerPairValuationRatio
  rw [maxIdentityMaxCommEq_5]
  simp [existsFrameFlat, min_comm]

theorem unfoldEquivPermEq_3 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat x) = eighthPowerGapRatio w x := by
  unfold eighthPowerGapRatio
  rw [maxIdentityMaxCommEq_5]
  congr 2
  simp only [eighthPowerDifference, existsFrameFlat]
  simp
  linear_combination -heq

theorem powLeMax_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (eighthPowerDifference a) ≤ M ^ 8) (h13 : w (coordinateWronskian D a 1 3) ≤ Q) (hB : N * w (equivPerm_8 D δ a) ≤ B) :
    w (coordinateWronskian D a 1 3) * N ^ 9 * w (coordinateWronskian D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (scaledDifferentialMinor D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have ha2Impl : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1) =
      equivPerm_8 D δ a * a 2 ^ 14 - (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3 ^ 2) := by
    unfold equivPerm_8; field_simp; ring
  have e1 : w (coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1)) =
      w (coordinateWronskian D a 1 3) * N ^ 9 * w (coordinateWronskian D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (equivPerm_8 D δ a) * N ^ 14 = N * w (equivPerm_8 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (eighthPowerDifference a) * w (a 0) * w (coordinateWronskian D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem powLeMax_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (equivPerm_6 D δ a) ≤ B) :
    w (scaledDifferentialMinor D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (coordinateWronskian D a 1 3) * w (coordinateWronskian D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : scaledDifferentialMinor D δ a 0 ^ 2 = equivPerm_6 D δ a * a 0 ^ 7 - a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3 := by
    unfold equivPerm_6; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (equivPerm_6 D δ a) * N ^ 7 = N * w (equivPerm_6 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem mulEqAdd_175 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * coordinateWronskian D c 0 3 = c 0 * coordinateWronskian D c 2 3 + c 3 * coordinateWronskian D c 0 2 := by
  simp only [coordinateWronskian]; ring

theorem mulIdentity_1402 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by
  simp only [coordinateWronskian]; ring

theorem powIdentity_618 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ h8Impl
  push_cast at hD
  linear_combination hD

theorem powEqEquivPerm_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3 = c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 := by
  have hD := powIdentity_618 D c h8Impl heq
  simp only [coordinateWronskian, eighthPowerDifference]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem powIdentity_436 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * coordinateWronskian D c 3 2 = c 1 ^ 7 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * coordinateWronskian D c 0 2 := by
  have hD := powIdentity_618 D c h8Impl heq
  simp only [coordinateWronskian]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem maxIdentityMaxCommEq_8 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w (equivPermLam 1 x) = maxCoordinateValuation w x := by
  rw [maxIdentity_203, maxIdentity_203]
  simp only [equivPermLam]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem maxIdentityMaxCommEq_2 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordinateValuation w (equivPermLam 3 x) = maxCoordinateValuation w x := by
  rw [maxIdentity_203, maxIdentity_203]
  simp only [equivPermLam]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem powIdentity_1046 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 x) 2 ^ 2 = scaledDifferentialMinor D δ (equivPermLam 3 x) 0 ^ 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivativeEqMul_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ maxCoordinateValuation w a) (h2 : w (a 2) = maxCoordinateValuation w a) :
    derivativeInProof_2 D w δ a = maxCoordinateValuation w a * w (equivPerm_8 D δ a) := by
  simp [derivativeInProof_2, h0, h2]

theorem derivativeEqMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = maxCoordinateValuation w a) :
    derivativeInProof_2 D w δ a = maxCoordinateValuation w a * w (equivPerm_6 D δ a) := by
  simp [derivativeInProof_2, h0]

theorem mulLtPow_5 (N M Q q X : Γ) (hMLtN : M < N) (hMPos : 0 < M) (hXPos : 0 < X)
    (hNpos : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos hMPos hXPos) (pow_pos hNpos 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ hMLtN zero_le (by norm_num)))

theorem powStrictBound_94 (N M Q p X m : Γ) (hMLtN : M < N) (hXPos : 0 < X) (hNpos : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
        (mul_pos hXPos (pow_pos hNpos 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem powStrictBound_58 (N M Q p X t m : Γ) (hMLtN : M < N) (hXPos : 0 < X) (hNpos : 0 < N)
    (hQPos : 0 < Q) (hPPos : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hMLtN.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos hXPos (pow_pos hNpos 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
          (mul_pos (mul_pos hNpos hQPos) hPPos)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem mulLtPow_10 (N M Q p X t a m : Γ) (hMLtN : M < N) (hNpos : 0 < N)
    (hXPos : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hT2Impl : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos hXPos (pow_pos hNpos 13)) ht
  have coefficientNormMvPolynomial : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
        (mul_pos hXPos (pow_pos hNpos 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (hT2Impl.trans_le hL) (max_lt (hm hL) (coefficientNormMvPolynomial.trans_le hL))))

theorem univBound_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hNpos : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (hc2Impl : w (c 2) = N) (hc3 : w (c 3) = N)
    (h01Impl : w (coordinateWronskian D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    (h23 : w (coordinateWronskian D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) ≤ w (coordinateWronskian D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) ≤ w (coordinateWronskian D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) = Q at h01Impl h23 ⊢
  have hQPos : 0 < Q := lt_of_le_of_lt zero_le h01Impl
  rcases le_or_gt Q (w (coordinateWronskian D c 0 2)) with hAddSubgroupBound | hAddSubgroupBound
  · exact Or.inl hAddSubgroupBound
  rcases le_or_gt Q (w (coordinateWronskian D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (coordinateWronskian D c j i) = w (coordinateWronskian D c i j) := fun i j => by
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (coordinateWronskian D c i i) < Q := fun i => by
    rw [show coordinateWronskian D c i i = 0 by simp only [coordinateWronskian]; ring, map_zero]; exact hQPos
  have hAddNeZero_2 : w (coordinateWronskian D c 0 3) < Q := by
    have e := congrArg w (mulEqAdd_175 D c)
    rw [map_mul, hc2Impl] at e
    have h : N * w (coordinateWronskian D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (coordinateWronskian D c 2 3) ≤ N * w (coordinateWronskian D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 hNpos
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left hAddSubgroupBound hNpos
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (coordinateWronskian D c 1 2) < Q := by
    have e := congrArg w (mulIdentity_1402 D c)
    rw [map_mul, hc3] at e
    have h : N * w (coordinateWronskian D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hc2Impl]; exact mul_lt_mul_of_pos_left h13 hNpos
      · rw [map_mul]
        calc w (c 1) * w (coordinateWronskian D c 2 3) ≤ N * w (coordinateWronskian D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 hNpos
    exact lt_of_mul_lt_mul_left h zero_le
  have hallImpl : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (coordinateWronskian D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hQPos)).2 hallImpl
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem nonnegativeLtX {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (h8Impl : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (algebraMapInProof_147 : coordinateWronskian D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (hradImpl : ToMultisetCondition D w δ c)
    (hz2 : maxNonnegative_3 D w δ c = X ^ 2) (integerInProof_16 : maxNonnegativeNonnegative D w δ c ≤ w 2 * X)
    (hscImpl : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) :
    pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
  have hvImpl : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := maxIdentity_203 w c
  have hSymbol_37 := maxIdentityMaxCommEq_5 w c
  have hSubmoduleEqOneLeIffNeZero_2 := maxIdentityMaxCommEq_8 w c
  have hSymbol_44 := maxIdentityMaxCommEq_2 w c
  set N := maxCoordinateValuation w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) with hQ
  set p := w (coordinateWronskian D c 0 1) with hp
  set q := w (coordinateWronskian D c 2 3) with hq
  have hXPos : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have hLeMaxRightIdentity_46 : M' ≤ N := hNe ▸ le_max_right _ _
  have hMPos : 0 < M := lt_of_lt_of_le (hvImpl 0) (le_max_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le hMPos hMN
  have hPPos : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 algebraMapInProof_147)
  have hle : ∀ i j, w (coordinateWronskian D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have hQPos : 0 < Q := lt_of_lt_of_le hPPos hpQ
  have hSymbol_57 : firstPairValuationRatio w c = M / N := rfl
  have hPowIdentity_823 : maxWronskianRatio D w c = Q / N ^ 2 := rfl
  have hMulEqPow_14 : firstPairValuationRatio w c * maxWronskianRatio D w c = M * Q / N ^ 3 := by
    rw [hSymbol_57, hPowIdentity_823, div_mul_div_comm, ← pow_succ']
  by_cases hem : firstPairValuationRatio w c < 1
  swap
  · exfalso
    unfold ToMultisetCondition at hradImpl
    simp only [hem, ↓reduceIte] at hradImpl
    obtain ⟨hA, hnb, -, -⟩ := hradImpl
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [hSymbol_57]; exact (div_lt_one₀ hNpos).2 h
    have h2 : M' = N := by
      have e : firstPairValuationRatio w (existsFrameFlat c) = M' / N := by
        unfold firstPairValuationRatio; rw [hSymbol_37]; simp [existsFrameFlat, hM']
      rw [e, div_eq_one_iff_eq hNpos.ne'] at hA
      exact hA
    have hValueIdentity : smallerPairValuationRatio w c = 1 := by
      have e : smallerPairValuationRatio w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self hNpos.ne'
    rw [hValueIdentity, one_pow] at hscImpl
    exact absurd hnb (not_lt.2 hscImpl)
  have hMLtN : M < N := (div_lt_one₀ hNpos).1 (hSymbol_57 ▸ hem)
  have hrad' := hradImpl
  unfold ToMultisetCondition at hrad'
  simp only [hem, ↓reduceIte] at hrad'
  obtain ⟨hpn, hmn⟩ := hrad'
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := hMulEqPow_14 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos hNpos 2) (pow_pos hNpos 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hR2Impl : w (scaledDifferentialMinor D δ c 2) < M * Q := by
    have h : w (scaledDifferentialMinor D δ c 2) / N ^ 3 < M * Q / N ^ 3 := hMulEqPow_14 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos hNpos 3) (pow_pos hNpos 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hMatrixIdentity_57 : M' = N := by
    refine le_antisymm hLeMaxRightIdentity_46 (not_lt.1 fun h => ?_)
    have h3 := max_lt hMLtN h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have hEquivPermEqBy_7 : w (eighthPowerDifference c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hEquivPermEqBy_3 : M ^ 8 ≤ w (eighthPowerDifference c) := by
    have e : smallerPairValuationRatio w c = M / N := by
      have e' : smallerPairValuationRatio w c = min M M' / N := rfl
      rw [e', hMatrixIdentity_57, min_eq_left hMN]
    rw [e, div_pow] at hscImpl
    have h := (div_le_div_iff₀ (pow_pos hNpos 8) (pow_pos hNpos 8)).1 hscImpl
    exact le_of_mul_le_mul_right h (pow_pos hNpos 8)
  have hbeqImpl : w (eighthPowerDifference c) = M ^ 8 := le_antisymm hEquivPermEqBy_7 hEquivPermEqBy_3
  have hEquivPermEqUnfold : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra hNeInProof
    have hlt : w (eighthPowerDifference c) < N ^ 8 := hbeqImpl ▸ pow_lt_pow_left₀ hMLtN zero_le (by norm_num)
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (eighthPowerDifference c) = w (c 3 ^ 8) := by
        rw [hEquivPermEqUnfold]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, hMatrixIdentity_57] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (eighthPowerDifference c) = w (c 2 ^ 8) := by
        rw [hEquivPermEqUnfold]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, hMatrixIdentity_57] at hlt
      exact lt_irrefl _ hlt
  have hc2Impl : w (c 2) = N := by
    rw [← hMatrixIdentity_57, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ hc2Impl
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have hOneBound_37 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have hSymbol_55 : firstPairValuationRatio w c ≠ 0 := by
    rw [hSymbol_57]; exact div_ne_zero hMPos.ne' hNpos.ne'
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
    have e : eighthPowerGapRatio w c = w (eighthPowerDifference c) / N ^ 8 := rfl
    rw [e, hbeqImpl, hSymbol_57, div_pow]
  have hExpIdentity_7 : weightedWronskianRatio D w c = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 := by
    unfold weightedWronskianRatio
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le hOneBound_37)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : weightedWronskianRatio D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [hExpIdentity_7, hMulEqPow_14] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hNpos 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : pairedWronskianRatio D w c * maxWronskianRatio D w c = max p q * Q / N ^ 4 := by
    have e : pairedWronskianRatio D w c = max p q / N ^ 2 := rfl
    rw [e, hPowIdentity_823, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have finsuppSingle_53 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos hMPos 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with h01Impl | h01Impl
    · have hm : M = w (c 1) := max_eq_right h01Impl
      have e := congrArg w (powEqEquivPerm_7 D c h8Impl heq)
      rw [map_mul, map_mul, map_pow, hc2Impl, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := finsuppSingle_53.le
      · rw [map_mul]; exact mul_le_mul' hEquivPermEqBy_7 (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left h01Impl
      have e := congrArg w (powIdentity_436 D c h8Impl heq)
      have hSymbol_49 : w (coordinateWronskian D c 3 2) = q := by
        rw [hq, show coordinateWronskian D c 3 2 = -coordinateWronskian D c 2 3 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, hSymbol_49] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have hSymbol_27 : w (coordinateWronskian D c 1 0) = p := by
          rw [hp, show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, hc2Impl, hSymbol_27]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := finsuppSingle_53.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact hEquivPermEqBy_7

  rw [hgoal, div_lt_iff₀ (pow_pos hNpos 4)]
  unfold maxNonnegativeNonnegative at integerInProof_16
  split_ifs at integerInProof_16 with finsuppSingle_53
  · have h := lt_of_le_of_lt integerInProof_16 (mul_lt_of_lt_one_left hXPos hw)
    rw [hgoal, div_lt_iff₀ (pow_pos hNpos 4)] at h
    exact h
  have algebraMapInProof_177 : ∀ k, derivativeInProof_2 D w δ (equivPermLam k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ k)) integerInProof_16
  have hLtOfLeOfLtDistinct : w (c 0) ≠ N := (lt_of_le_of_lt hc0 hMLtN).ne
  have hC1LeN : w (c 1) ≠ N := (lt_of_le_of_lt hc1 hMLtN).ne
  have hB0 : N * w (equivPerm_8 D δ c) ≤ w 2 * X := by
    have h := algebraMapInProof_177 0
    rw [show equivPermLam 0 c = c from rfl, derivativeEqMul_5 D w δ c hLtOfLeOfLtDistinct hc2Impl] at h
    exact h
  have hB1 : N * w (equivPerm_8 D δ (equivPermLam 1 c)) ≤ w 2 * X := by
    have h := algebraMapInProof_177 1
    rw [derivativeEqMul_5 D w δ (equivPermLam 1 c) (hSubmoduleEqOneLeIffNeZero_2 ▸ hC1LeN) (hSubmoduleEqOneLeIffNeZero_2 ▸ hc3), hSubmoduleEqOneLeIffNeZero_2] at h
    exact h
  have frameInProof_3 : N * w (equivPerm_6 D δ (equivPermLam 3 c)) ≤ w 2 * X := by
    have h := algebraMapInProof_177 3
    rw [derivativeEqMul_4 D w δ (equivPermLam 3 c) (hSymbol_44 ▸ hc3), hSymbol_44] at h
    exact h
  have hC0Impl := powLeMax_42 D w δ c N M Q (w 2 * X) hc2Impl hc3 hNpos.ne' hc0 hEquivPermEqBy_7
    (hle 1 3) hB0
  have hcomapImpl := powLeMax_42 D w δ (equivPermLam 1 c) N M Q (w 2 * X) hc3 hc2Impl hNpos.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact hEquivPermEqBy_7)
    (hle 0 2) hB1
  have hC3 := powLeMax_25 D w δ (equivPermLam 3 c) N (w 2 * X) hc3 hNpos.ne' frameInProof_3
  have hp1 : w (coordinateWronskian D (equivPermLam 1 c) 0 1) = p := by
    rw [hp, show coordinateWronskian D (equivPermLam 1 c) 0 1 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian, equivPermLam]; simp,
      Valuation.map_neg]
  have h13 : w (coordinateWronskian D (equivPermLam 1 c) 1 3) = w (coordinateWronskian D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, powIdentity_1046, map_pow] at hcomapImpl
  have hMBound : w (scaledDifferentialMinor D δ (equivPermLam 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine hC3.trans (max_le_max le_rfl ?_)
    have e1 : w (equivPermLam 3 c 1) = N := hc2Impl
    have e3Impl : w (coordinateWronskian D (equivPermLam 3 c) 2 3) = p := by
      rw [hp, show coordinateWronskian D (equivPermLam 3 c) 2 3 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian, equivPermLam]; simp,
        Valuation.map_neg]
    have e4 : w (coordinateWronskian D (equivPermLam 3 c) 1 3) ≤ Q := by
      rw [show coordinateWronskian D (equivPermLam 3 c) 1 3 = -coordinateWronskian D c 0 2 by simp only [coordinateWronskian, equivPermLam]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, e3Impl]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) e4)
      zero_le

  have hByIdentity_601 : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have hqQ : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
            (mul_pos hMPos hQPos)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have hUnivBoundIdentity := univBound_24 D w c N hNpos (hc0.trans hMN) (hc1.trans hMN) hc2Impl hc3
    hByIdentity_601 hqQ
  have hHNposIdentity_2 := mulLtPow_5 N M Q q X hMLtN hMPos hXPos hNpos hqb hY
  have hPowEqBy_350 : p * Q < X * N ^ 4 := by
    rcases hUnivBoundIdentity with hAddSubgroupBound | h13
    · exact mulLtPow_10 N M Q p X (w 2) _ _ hMLtN hNpos hXPos hw hY hAddSubgroupBound hcomapImpl
        (powStrictBound_58 N M Q p X (w 2) _ hMLtN hXPos hNpos hQPos hPPos hw hMBound)
    · exact mulLtPow_10 N M Q p X (w 2) _ _ hMLtN hNpos hXPos hw hY h13 hC0Impl
        (powStrictBound_94 N M Q p X _ hMLtN hXPos hNpos
          (pow_le_pow_left₀ zero_le hR2Impl.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact hPowEqBy_350
  · exact hHNposIdentity_2

theorem nonnegativeLtX_2 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) :
    pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h8Impl : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have finsuppSingle_53 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, integerInProof_16⟩, -⟩ := hfull
  have hBallIdentity_4 : SubMatrixRelEqCases D b := by
    have h := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) finsuppSingle_53 S.subgroupEquivIdentity hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact nonnegativeLtX D S.finsuppStrictBound S.δ0 b X h8Impl hBallIdentity_4.ne hBallIdentity_4.eq
      (hBallIdentity_4.atTopAlgebraMap 0 1 (by decide)) finsuppSingle_53 hX hs hz2 integerInProof_16 hIooIdentity
  · have hByIdentity_659 : SubMatrixRelEqCases D (existsFrameFlat b) := by
      have h := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) finsuppSingle_53 S.subgroupEquivIdentity hζ ha (i, true)).1
      rw [hb]; exact h
    have key := nonnegativeLtX D S.finsuppStrictBound S.δ0 (existsFrameFlat b) X h8Impl hByIdentity_659.ne hByIdentity_659.eq
      (hByIdentity_659.atTopAlgebraMap 0 1 (by decide)) finsuppSingle_53 hX hs hz2 integerInProof_16
      (by rw [unfoldMinCommEq, unfoldEquivPermEq_3 _ _ hBallIdentity_4.eq]; exact hIooIdentity)
    rwa [nonnegativeIdentity_34, unfoldLeAntisymmEq_22] at key

theorem addIdentity_1198 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    existsFrameFlat b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem addEqI (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem unfoldLeAntisymmEq_32 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (existsFrameFlat b i) ≤ _
    rw [addIdentity_1198]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (existsFrameFlat b (i + 2)) := by
          rw [addIdentity_1198, addEqI]
      _ ≤ _ := Finset.le_sup (f := fun j => w (existsFrameFlat b j)) (Finset.mem_univ _)

theorem addIdentity_1261 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (existsFrameFlat b) i j = coordinateWronskian D b (i + 2) (j + 2) := by
  simp only [coordinateWronskian, addIdentity_1198]

theorem unfoldLeAntisymmEq_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_32]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (coordinateWronskian D (existsFrameFlat b) q.1 q.2) ≤ _
    rw [addIdentity_1261]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (coordinateWronskian D b q.1 q.2) ≤ _
    calc w (coordinateWronskian D b q.1 q.2) = w (coordinateWronskian D (existsFrameFlat b) (q.1 + 2) (q.2 + 2)) := by
          rw [addIdentity_1261, addEqI, addEqI]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem nonnegativeIdentity_25 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [unfoldLeAntisymmEq_32, addIdentity_1261, addIdentity_1261, max_comm]
  rfl

theorem unfoldMinCommEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    smallerPairValuationRatio w (existsFrameFlat b) = smallerPairValuationRatio w b := by
  unfold smallerPairValuationRatio
  rw [unfoldLeAntisymmEq_32, min_comm]
  rfl

theorem unfoldLinearCombinationEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio
  rw [unfoldLeAntisymmEq_32]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem xIdentity_163 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (hIooIdentity : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) (hG : pairedWronskianRatio D w c * maxWronskianRatio D w c < X) (hs : ToMultisetCondition D w δ c)
    (hz2 : maxNonnegative_3 D w δ c = X ^ 2) : w (submoduleInProof_673 D c) = X := by
  have hle : ∀ j, w (c j) ≤ maxCoordinateValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have inlInr : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c := max_le (hle 0) (hle 1)
  have hNmax : maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : firstPairValuationRatio w c < 1 := by
    by_contra hcon
    unfold ToMultisetCondition at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have hCeilLeIdentity : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ inlInr).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
      have : firstPairValuationRatio w (existsFrameFlat c) = max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c := by
        unfold firstPairValuationRatio; rw [unfoldLeAntisymmEq_32]; rfl
      rw [this, div_eq_one_iff_eq inlInr.ne'] at h1
      exact h1
    have hValueIdentity : smallerPairValuationRatio w c = 1 := by
      unfold smallerPairValuationRatio; rw [hCeilLeIdentity, h23, min_self, div_self inlInr.ne']
    rw [hValueIdentity, one_pow] at hIooIdentity
    exact absurd (lt_of_le_of_lt hIooIdentity h2) (lt_irrefl _)
  have hmlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := (div_lt_one₀ inlInr).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [hNmax, max_eq_right h]
    · exfalso; rw [hNmax, max_eq_left h] at hmlt; exact lt_irrefl _ hmlt
  have hscImpl : smallerPairValuationRatio w c = firstPairValuationRatio w c := by
    unfold smallerPairValuationRatio firstPairValuationRatio; rw [h23, min_eq_left hmN]
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := div_ne_zero hm0.ne' inlInr.ne'
  have hmem : max (w (c 0)) (w (c 1)) = firstPairValuationRatio w c * maxCoordinateValuation w c :=
    (div_mul_cancel₀ _ inlInr.ne').symm
  have hEquivPermEqBy_8 : w (eighthPowerDifference c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold eighthPowerDifference
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
    apply le_antisymm
    · unfold eighthPowerGapRatio firstPairValuationRatio
      rw [div_pow, div_le_iff₀ (pow_pos inlInr 8), div_mul_cancel₀ _ (pow_ne_zero 8 inlInr.ne')]
      exact hEquivPermEqBy_8
    · rw [← hscImpl]; exact hIooIdentity
  have hbe : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 inlInr.ne')] at this
    exact this
  have hc3 : w (c 3) = maxCoordinateValuation w c := by
    by_contra h3
    have h3Impl : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = maxCoordinateValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
    have hvImpl : w (c 2 ^ 8 - c 3 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ h3Impl zero_le (by norm_num)
    rw [← hdiff, hbe] at hvImpl
    exact absurd hvImpl (pow_lt_pow_left₀ hmlt zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : eighthPowerDifference c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold eighthPowerDifference; ring
    have hs2Impl : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have hSBound_4 : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have hrestImpl : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' hs2Impl hSBound_4)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have hValuationIdentity_22 : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl hrestImpl
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe hValuationIdentity_22.ne
  have hOneBound_37 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have hExpIdentity_7 : weightedWronskianRatio D w c = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4 := by
    unfold weightedWronskianRatio
    rw [hnb, max_eq_left (mul_le_of_le_one_left' hOneBound_37),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ hEmNeZero) (pow_ne_zero _ hEmNeZero))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hMaxIdentity_8 : maxNonnegative_3 D w δ c = max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4) := by
    unfold maxNonnegative_3
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), hExpIdentity_7, max_eq_left zero_le]
  have hX : X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 := by
    have hlt : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at hMaxIdentity_8
    have h4 : X ^ 2 = ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2) ^ 2 := by
      rcases le_total ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4) with h | h
      · calc X ^ 2 = _ := hMaxIdentity_8
          _ = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at hMaxIdentity_8; exact absurd hMaxIdentity_8 hlt.ne'
    rcases lt_trichotomy X ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have hE0 : 0 < maxWronskianRatio D w c := by
    by_contra h
    have h0 : maxWronskianRatio D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c * firstPairValuationRatio w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := maxWronskianRatio D w c) ?_ zero_le
    calc pairedWronskianRatio D w c * maxWronskianRatio D w c < X := hG
      _ = maxWronskianRatio D w c * firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (coordinateWronskian D c j i) = w (coordinateWronskian D c i j) := by
    intro i j; unfold coordinateWronskian; exact Valuation.map_sub_swap w _ _
  have hPosOfMulPosRightIdentity : 0 < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := mul_pos hE0 (pow_pos inlInr 2)
  have hunitInProof_6 := hs
  unfold ToMultisetCondition at hunitInProof_6
  rw [if_pos hem] at hunitInProof_6
  have hPowIdentity_624 : w (coordinateWronskian D c 0 1) < firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 :=
    (div_lt_iff₀ (pow_pos inlInr 2)).1 hunitInProof_6.1
  have hPowIdentity_225 : w (coordinateWronskian D c 0 1) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 :=
    lt_of_lt_of_le hPowIdentity_624 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have hSymbol_7 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    calc w (coordinateWronskian D c 2 3) ≤ max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := le_max_right _ _
      _ = pairedWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')).symm
      _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos inlInr 2)
  have hQ : max (w (coordinateWronskian D c 3 0)) (w (coordinateWronskian D c 3 1)) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have hPowBound_74 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hAddLePmin : ∀ k, w (coordinateWronskian D c 3 k) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
        w (coordinateWronskian D c 2 k) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro k hk
      have hidImpl : c 3 * coordinateWronskian D c 2 k = c 2 * coordinateWronskian D c 3 k + c k * coordinateWronskian D c 2 3 := by unfold coordinateWronskian; ring
      refine lt_of_mul_lt_mul_left (a := maxCoordinateValuation w c) ?_ zero_le
      calc maxCoordinateValuation w c * w (coordinateWronskian D c 2 k) = w (c 3 * coordinateWronskian D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * coordinateWronskian D c 3 k + c k * coordinateWronskian D c 2 3) := by rw [hidImpl]
        _ ≤ max (w (c 2 * coordinateWronskian D c 3 k)) (w (c k * coordinateWronskian D c 2 3)) :=      Valuation.map_add w _ _
        _ < maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (coordinateWronskian D c 3 k) ≤ maxCoordinateValuation w c * w (coordinateWronskian D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk inlInr
          · calc w (c k) * w (coordinateWronskian D c 2 3) ≤ maxCoordinateValuation w c * w (coordinateWronskian D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hSymbol_7 inlInr
    have hii : ∀ i, w (coordinateWronskian D c i i) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i => by
      unfold coordinateWronskian; rw [sub_self, Valuation.map_zero]; exact hPosOfMulPosRightIdentity
    have memComplSingletonIff := hAddLePmin 0 hPowBound_74
    have h21 := hAddLePmin 1 h31
    have hAddSubgroupBound : w (coordinateWronskian D c 0 2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact memComplSingletonIff
    have h12 : w (coordinateWronskian D c 1 2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact h21
    have hAddNeZero_2 : w (coordinateWronskian D c 0 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact hPowBound_74
    have h13 : w (coordinateWronskian D c 1 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact h31
    have h10Impl : w (coordinateWronskian D c 1 0) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact hPowIdentity_225
    have h32 : w (coordinateWronskian D c 3 2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [hswap]; exact hSymbol_7
    have hallImpl : ∀ i j, w (coordinateWronskian D c i j) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact hPowIdentity_225 | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h10Impl | exact h12
          | exact h13 | exact memComplSingletonIff | exact h21 | exact hSymbol_7 | exact hPowBound_74 | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    have hsup : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c q.1 q.2) := by
      rw [← hq]; unfold maxWronskianRatio; exact div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')
    exact lt_irrefl _ (hsup ▸ hallImpl q.1 q.2)
  have he : coordinateWronskian D c 3 0 * c 1 - coordinateWronskian D c 3 1 * c 0 = c 3 * coordinateWronskian D c 1 0 := by unfold coordinateWronskian; ring
  have logHeightLeFinrank : w (c 3 * coordinateWronskian D c 1 0) < max (w (c 0)) (w (c 1)) * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc maxCoordinateValuation w c * w (coordinateWronskian D c 0 1) < maxCoordinateValuation w c * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
          mul_lt_mul_of_pos_left hPowIdentity_624 inlInr
      _ = firstPairValuationRatio w c * maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hkeyImpl : w (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with h01Impl | h01Impl
    · rw [max_eq_left h01Impl] at logHeightLeFinrank hsum
      have hu : w (coordinateWronskian D c 3 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have hvImpl : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
          rcases le_total (w (coordinateWronskian D c 3 0)) (w (coordinateWronskian D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (coordinateWronskian D c 3 0 * c 1) = w (coordinateWronskian D c 3 1) * w (c 0) := by
          rw [show coordinateWronskian D c 3 0 * c 1 = coordinateWronskian D c 3 1 * c 0 + c 3 * coordinateWronskian D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at logHeightLeFinrank ⊢; rw [hvImpl]; exact logHeightLeFinrank.trans_eq (mul_comm _ _)
        have h2 : w (coordinateWronskian D c 3 0 * c 1) < w (coordinateWronskian D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, hvImpl]
          calc w (coordinateWronskian D c 3 0) * w (c 1) ≤ w (coordinateWronskian D c 3 0) * w (c 0) := mul_le_mul' le_rfl h01Impl
            _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 0 = coordinateWronskian D c 3 0 * (c 0 + c 1) - c 3 * coordinateWronskian D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at logHeightLeFinrank ⊢; rw [hu, hsum]
        exact logHeightLeFinrank.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right h01Impl] at logHeightLeFinrank hsum
      have hvImpl : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
        by_contra hvImpl
        have hv' := lt_of_le_of_ne (hP 3 1) hvImpl
        have hu : w (coordinateWronskian D c 3 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
          rcases le_total (w (coordinateWronskian D c 3 0)) (w (coordinateWronskian D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ hvImpl
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (coordinateWronskian D c 3 0 * c 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (coordinateWronskian D c 3 0 * c 1) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := by
          rw [show coordinateWronskian D c 3 0 * c 1 = coordinateWronskian D c 3 1 * c 0 + c 3 * coordinateWronskian D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (coordinateWronskian D c 3 1) * w (c 0) ≤ w (coordinateWronskian D c 3 1) * w (c 1) := mul_le_mul' le_rfl h01Impl
              _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact logHeightLeFinrank.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 1 = coordinateWronskian D c 3 1 * (c 0 + c 1) + c 3 * coordinateWronskian D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) * c 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, hvImpl, hsum]
        simp only [Valuation.map_mul] at logHeightLeFinrank ⊢; rw [hvImpl, hsum]
        exact logHeightLeFinrank.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : submoduleInProof_673 D c = (coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold submoduleInProof_673 coordinateWronskian; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, hkeyImpl, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 inlInr.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem xIdentity_154 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (hG : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) = X ^ 2) :
    S.finsuppStrictBound (submoduleInProof_673 D (resultantIffRoots s b)) = X := by
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_179 := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' ha (i, s)).1
  have hAlgebraMapIdentity_177 := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' ha (i, false)).1
  subst hb
  refine xIdentity_163 D S.finsuppStrictBound S.δ0 (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) X hAlgebraMapIdentity_179.ne
    hAlgebraMapIdentity_179.eq hw2Impl ?_ ?_ hs hz2
  · cases s
    · exact hIooIdentity
    · show smallerPairValuationRatio S.finsuppStrictBound (existsFrameFlat _) ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound (existsFrameFlat _)
      rw [unfoldMinCommEq_2,
        unfoldLinearCombinationEq _ (evalEqZero_3 (algebraMap K F z) i a) hAlgebraMapIdentity_177.eq]
      exact hIooIdentity
  · cases s
    · exact hG
    · show pairedWronskianRatio D S.finsuppStrictBound (existsFrameFlat _) * maxWronskianRatio D S.finsuppStrictBound (existsFrameFlat _) < X
      rw [nonnegativeIdentity_25, unfoldLeAntisymmEq_18]
      exact hG

theorem powBoundInProof_1602 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8) :
    w (submoduleInProof_673 D c) ^ 2 ≤ weightedWronskianRatio D w c := by
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have hOneBound_37 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by
    rw [firstPairValuationRatio]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) inlInr
  have hpos : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * firstPairValuationRatio w c ^ 4 := by
    rw [weightedWronskianRatio, hnb, max_eq_left (mul_le_of_le_one_left' hOneBound_37)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hEmNeZero) (pow_ne_zero 8 hEmNeZero))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ firstPairValuationRatio w c * maxCoordinateValuation w c := by
    rw [firstPairValuationRatio, div_mul_cancel₀ _ inlInr]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = coordinateWronskian D c 3 0 + coordinateWronskian D c 3 1 := by
      simp only [coordinateWronskian, map_add]; ring
    rw [e, maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (submoduleInProof_673 D c) ≤ maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2 := by
    rw [submoduleInProof_673, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 inlInr) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ^ 2 * (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2 * maxCoordinateValuation w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (maxCoordinateValuation w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (submoduleInProof_673 D c) ^ 2 ≤ (maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = maxWronskianRatio D w c ^ 4 * firstPairValuationRatio w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem xEqY_66 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem algebraMapMapOfNatLt_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 ∧ S.finsuppStrictBound 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨xEqY_66 ((Valuation.ne_zero_iff _).mpr hNeInProof)
    ((Valuation.ne_zero_iff _).mpr hNeInProof) (S.size d 2) ?_, hs⟩
  rw [S.hPrimrecSuccEqZero, h2]; exact S.const d 2

theorem univSupInsertEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [maxCoordinateValuation, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem matrixConsValZeroEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c ∧ eighthPowerGapRatio w (existsFrameFlat c) = eighthPowerGapRatio w c ∧ smallerPairValuationRatio w (existsFrameFlat c) = smallerPairValuationRatio w c := by
  have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
    rw [univSupInsertEq, univSupInsertEq]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
      simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [eighthPowerGapRatio, eighthPowerGapRatio, hA, hbe]
  · rw [smallerPairValuationRatio, smallerPairValuationRatio, hA]
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem reduceIteEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    eighthPowerGapRatio w (resultantIffRoots s c) = eighthPowerGapRatio w c ∧ smallerPairValuationRatio w (resultantIffRoots s c) = smallerPairValuationRatio w c := by
  cases s
  · simp [resultantIffRoots]
  · simp only [resultantIffRoots, ↓reduceIte]
    exact (matrixConsValZeroEq w c heq).2

theorem oneStrictBound_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hNeInProof : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hIooIdentity : smallerPairValuationRatio w b ^ 8 ≤ eighthPowerGapRatio w b) (s : Bool)
    (hs : ToMultisetCondition D w δ (resultantIffRoots s b)) : firstPairValuationRatio w (resultantIffRoots s b) < 1 := by
  have hsdImpl := reduceIteEq w b heq s
  have hne' : ∀ j, resultantIffRoots s b j ≠ 0 := by
    intro j; cases s
    · simpa [resultantIffRoots] using hNeInProof j
    · fin_cases j <;> simp [resultantIffRoots, existsFrameFlat, hNeInProof]
  have hpos : 0 < maxCoordinateValuation w (resultantIffRoots s b) := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold ToMultisetCondition at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (matrixConsValZeroEq w (resultantIffRoots s b) (by
      cases s
      · simpa [resultantIffRoots] using heq
      · simp only [resultantIffRoots, ↓reduceIte, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, firstPairValuationRatio, le_div_iff₀ hpos, one_mul] at h
    rw [firstPairValuationRatio, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hscImpl : 1 ≤ smallerPairValuationRatio w (resultantIffRoots s b) := by
      rw [smallerPairValuationRatio, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [hsdImpl.1, hsdImpl.2] at *
    have := one_le_pow₀ (n := 8) hscImpl
    exact absurd (lt_of_lt_of_le h2 (this.trans hIooIdentity)) (lt_irrefl _)

theorem algebraMapInProof_115 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) :
    SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hs S.subgroupEquivIdentity hz' ha (i, false)).1
  simpa [subMemSubmodule, resultantIffRoots] using this

theorem algebraMapHsLt (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (d : S.Dir) :
    firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) < 1 ∧ ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s b) := by
  subst hb
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  have hem := oneStrictBound_40 D S.finsuppStrictBound S.δ0 _ aevalElim_16.ne aevalElim_16.eq hIooIdentity s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := algebraMapInProof_140 hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem powBoundInProof_1192 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (d : S.Dir) (hdrop : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8) :
    maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ≤ X ^ 2 ∧ eighthPowerGapRatio (S.w d) (resultantIffRoots s b) < firstPairValuationRatio (S.w d) (resultantIffRoots s b) ^ 8 ∧
      S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) ≤ X := by
  have hradImpl := (algebraMapHsLt hC hT S a z hz ha i b hb hIooIdentity s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  rw [← hb] at aevalElim_16
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((algebraMapMapOfNatLt_2 S d).1 ▸
    (algebraMapMapOfNatLt_2 S d).2) (S.ap d) hz' ha (i, s)).2
  have hch' : subMemSubmodule a (algebraMap K F z) (i, s) = resultantIffRoots s b := by simp [subMemSubmodule, hb]
  rw [hch'] at hch
  have hz2 : maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ≤ X ^ 2 := (hch hradImpl).1 ▸ htop.1.2.2.2 d
  have hsdImpl := reduceIteEq (S.w d) b aevalElim_16.eq s
  have hlt : eighthPowerGapRatio (S.w d) (resultantIffRoots s b) < firstPairValuationRatio (S.w d) (resultantIffRoots s b) ^ 8 := by
    rw [hsdImpl.1]
    refine lt_of_lt_of_le hdrop ?_
    rw [← hsdImpl.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [smallerPairValuationRatio, firstPairValuationRatio]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have hgeImpl : S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) := by
    rw [maxNonnegative_3, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (hgeImpl.trans hz2)

theorem xLtY_18 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ logLeNatAbs x < logLeNatAbs y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem absurdNotLeLe_2 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  by_contra hc
  exact absurd h (not_le.mpr (xLtY_18 hx (Or.inr (not_le.mp hc))))

theorem mulEqAdd_164 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem primrecSuccIdentity_216 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem subIdentity_254 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (hw2Impl : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with hAEqAdd
  have hA : w A = 1 := by rw [hAEqAdd, w.map_div, heq, div_self hc1.ne']
  have tailInProof_5 : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [hAEqAdd]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ hw2Impl)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have e3Impl : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have e4 : w (A ^ 8 - 1) = 1 := by
    have := step _ e3Impl
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, e3Impl, this, one_mul]
  exact absurd tailInProof_5 (by rw [e4]; exact lt_irrefl _)

theorem powIdentity_885 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : firstPairValuationRatio w c < 1) (hIooIdentity : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) :
    eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 ∧ smallerPairValuationRatio w c = firstPairValuationRatio w c := by
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by rwa [firstPairValuationRatio, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have e := univSupInsertEq w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have hscImpl : smallerPairValuationRatio w c = firstPairValuationRatio w c := by rw [smallerPairValuationRatio, firstPairValuationRatio, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (hscImpl ▸ hIooIdentity), hscImpl⟩
  rw [eighthPowerGapRatio, firstPairValuationRatio, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem xEqPow_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hOneBound_37 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8) (hG : pairedWronskianRatio D w c * maxWronskianRatio D w c < X)
    (hz2 : maxNonnegative_3 D w δ c = X ^ 2) : X = maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2 := by
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by
    rw [firstPairValuationRatio]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have hmxImpl : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = firstPairValuationRatio w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hOneBound_37)
  have hp : weightedWronskianRatio D w c = (maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 2) ^ 2 := by
    rw [weightedWronskianRatio, hmxImpl, hnb]
    field_simp
  have hz : maxNonnegative_3 D w δ c = max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) := by
    rw [maxNonnegative_3, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem nonnegativeIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    pairedWronskianRatio D w (resultantIffRoots s c) = pairedWronskianRatio D w c ∧ maxWronskianRatio D w (resultantIffRoots s c) = maxWronskianRatio D w c := by
  cases s
  · simp [resultantIffRoots]
  simp only [resultantIffRoots, ↓reduceIte]
  have hA := (matrixConsValZeroEq w c heq).1
  have hτ : ∀ i, existsFrameFlat c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = existsFrameFlat c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [pairedWronskianRatio, pairedWronskianRatio, hA]
    simp only [coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [maxWronskianRatio, maxWronskianRatio, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : coordinateWronskian D (existsFrameFlat c) q.1 q.2 = coordinateWronskian D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [coordinateWronskian, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : coordinateWronskian D c q.1 q.2 = coordinateWronskian D (existsFrameFlat c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [coordinateWronskian]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem powIdentity_578 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b)
    (hG : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X) (s : Bool) (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b))
    (hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) = X ^ 2) (d : S.Dir)
    (hdrop : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8) :
    (∀ j, resultantIffRoots s b j ≠ 0) ∧ firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) < 1 ∧ eighthPowerGapRatio S.finsuppStrictBound (resultantIffRoots s b) = firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) ^ 8 ∧
      X = maxWronskianRatio D S.finsuppStrictBound (resultantIffRoots s b) ^ 2 * firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) ^ 2 ∧
      ToMultisetCondition D (S.w d) (S.δ d) (resultantIffRoots s b) ∧ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ≤ X ^ 2 ∧
      S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) ≤ X ∧
      S.w d (resultantIffRoots s b 0) = S.w d (resultantIffRoots s b 1) ∧
      S.w d (resultantIffRoots s b 0 / resultantIffRoots s b 1 - 1) < 1 := by
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  rw [← hb] at aevalElim_16
  have hNeInProof : ∀ j, resultantIffRoots s b j ≠ 0 := by
    intro j; cases s
    · simpa [resultantIffRoots] using aevalElim_16.ne j
    · fin_cases j <;> simp [resultantIffRoots, existsFrameFlat, aevalElim_16.ne]
  obtain ⟨hem, hradImpl⟩ := algebraMapHsLt hC hT S a z hz ha i b hb hIooIdentity s hs d
  have hsdImpl := reduceIteEq S.finsuppStrictBound b aevalElim_16.eq s
  have hne' := nonnegativeIdentity_29 D S.finsuppStrictBound b aevalElim_16.eq s
  have disjointInProof_23 : smallerPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound (resultantIffRoots s b) := by rwa [hsdImpl.1, hsdImpl.2]
  have hnb := (powIdentity_885 S.finsuppStrictBound (resultantIffRoots s b) (hNeInProof 0) hem disjointInProof_23).1
  have hw2Impl := S.small
  push_cast at hw2Impl
  have hOneBound_37 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.finsuppStrictBound.map_mul]
    exact mul_le_one' hw2Impl.le hw2Impl.le
  have hX := xEqPow_9 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) X hOneBound_37 (hNeInProof 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨hSymbol_59, hlt, symbolInProof_6⟩ :=
    powBoundInProof_1192 hC hT S a z X hz ha htop i b hb hIooIdentity s hs d hdrop
  have hpos : 0 < maxCoordinateValuation (S.w d) (resultantIffRoots s b) := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) le_sup_left
  have hlt' : S.w d (resultantIffRoots s b 0 ^ 8 - resultantIffRoots s b 1 ^ 8) <
      max (S.w d (resultantIffRoots s b 0)) (S.w d (resultantIffRoots s b 1)) ^ 8 := by
    rw [eighthPowerGapRatio, firstPairValuationRatio, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have hSymbol_10 : S.w d 2 < 1 := (algebraMapMapOfNatLt_2 S d).1 ▸ hw2Impl
  obtain ⟨h01Impl, hA⟩ := subIdentity_254 (S.w d) (resultantIffRoots s b) (hNeInProof 1) hSymbol_10 hlt'
  exact ⟨hNeInProof, hem, hnb, hX, hradImpl, hSymbol_59, symbolInProof_6, h01Impl, hA⟩

theorem powBoundInProof_1432 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem powBoundInProof_1482 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have h8Impl : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := powBoundInProof_1432 w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem injectiveIdentityIdentity_6 {F : Type} [Field F] (h A detIsHomogeneous dA sh sAImpl injectiveIdentity E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (detIsHomogeneous / h) *
        (((E + h ^ 8 * injectiveIdentity + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * detIsHomogeneous -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * detIsHomogeneous + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (detIsHomogeneous / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (detIsHomogeneous / h) * A ^ 8 * 4 * ((sAImpl * detIsHomogeneous - sh * dA) / (A * h)) =
      h ^ 4 * (detIsHomogeneous / h) ^ 2 * ((injectiveIdentity / 2 - 4 * A ^ 7 * sAImpl - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem lamBound_62 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : eighthPowerDifference c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := powBoundInProof_1482 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have listHeightLog : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [eighthPowerDifference, h1]
  have hbeqImpl : eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [eighthPowerDifference]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, coordinateWronskian, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hValuationEqOne : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hCastSuccIdentity : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, hValuationEqOne, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have symbolInProof_6 : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [equivPermLam_2, ← hbeqImpl]
    generalize symbol D δ (eighthPowerDifference c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [eighthPowerDifference]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := injectiveIdentityIdentity_6 (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) listHeightLog hu0 h2
  rw [← hsym, ← hCastSuccIdentity, ← hla] at key
  rw [symbolInProof_6]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr listHeightLog)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem powIdentity_430 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem addIdentity_1090 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    deletedCoordinateMinor D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem symbolEqMul_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaledDifferentialMinor D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, scaledDifferentialMinor, addIdentity_1090, symbol,
    powIdentity_430 D _ _ h1, powIdentity_430 D _ _ h3]
  field_simp
  ring

theorem symbolLeMax_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaledDifferentialMinor D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [symbolEqMul_2 D δ c hc, map_mul]
  have mulIdentity_213 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [mulIdentity_213, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem symbolLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have hwA : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have derivationInProof_133 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have germInProof_15 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ hwA]
  have formHeightInProof_11 : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ derivationInProof_133]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left germInProof_15 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left formHeightInProof_11 _) (mul_le_mul_right (le_max_right _ _) _)

theorem powStrictBound_149 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem ltOfLtOfLeZeroLtIffEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairValuationRatio w c < 1) :
    w (c 3) = maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c := by
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [univSupInsertEq]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by rwa [firstPairValuationRatio, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ maxCoordinateValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have e := univSupInsertEq w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = maxCoordinateValuation w c := by
    by_contra hNeInProof
    have hLtOfLeOfNeIdentity : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 3) hNeInProof
    have h2 : w (c 2) = maxCoordinateValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 hNeInProof
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := powStrictBound_149 w (c 0) (c 3) (c 1) _ h0 hLtOfLeOfNeIdentity h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra hNeInProof
  have isUnitInProof_123 : w (c 2) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 2) hNeInProof
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := powStrictBound_149 w (c 1) (c 2) (c 0) _ h1 isUnitInProof_123 h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem powIdentity_429 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairValuationRatio w c < 1) (h01Impl : w (c 0) = w (c 1))
    (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c) (hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c * firstPairValuationRatio w c ^ 2) :
    w (c 3) = maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c ∧ w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
  obtain ⟨h3, h2⟩ := ltOfLtOfLeZeroLtIffEq w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < maxCoordinateValuation w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have symbolInProof_4 : firstPairValuationRatio w c * N = w (c 1) := by
    rw [firstPairValuationRatio, h01Impl, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have hPowEqDivMulCancel_3 : firstWronskianRatio D w c * N ^ 2 = w (coordinateWronskian D c 0 1) := by rw [firstWronskianRatio, hN, div_mul_cancel₀ _ hn2]
  have hnn' : pairedWronskianRatio D w c * N ^ 2 = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := by
    rw [pairedWronskianRatio, hN, div_mul_cancel₀ _ hn2]
  have valuationEp : maxWronskianRatio D w c * N ^ 2 = P := by rw [maxWronskianRatio, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, valuationEp]
  rw [hN] at hpos h3 h2
  have hle : w (coordinateWronskian D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hPosOfMulPosRightIdentity : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← symbolInProof_4]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : pairedWronskianRatio D w c * N ^ 2 < P := by
    rw [← valuationEp]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have matrixInProof_123 : w (coordinateWronskian D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have matrixInProof_157 : w (coordinateWronskian D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have maxInProof_115 : w (c 1) * w (coordinateWronskian D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left matrixInProof_157 hpos)
  have hMaxEqMapAdd_2 : w (coordinateWronskian D c 0 3) < P := by
    have e : c 1 * coordinateWronskian D c 0 3 = c 3 * coordinateWronskian D c 0 1 + c 0 * coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
    have h := w.map_add (c 3 * coordinateWronskian D c 0 1) (c 0 * coordinateWronskian D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h01Impl] at h
    have k1Impl : N * w (coordinateWronskian D c 0 1) < w (c 1) * P := by
      rw [← hPowEqDivMulCancel_3, ← symbolInProof_4, ← valuationEp]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have k2Impl : w (c 1) * w (coordinateWronskian D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt k1Impl k2Impl)) zero_le
  have valueEqZero_94 : w (coordinateWronskian D c 1 2) < P := by
    have e : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
    have h := w.map_sub (c 2 * coordinateWronskian D c 1 3) (c 1 * coordinateWronskian D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) maxInProof_115)) zero_le
  have hMaxEqMapAdd : w (coordinateWronskian D c 0 2) < P := by
    have e : c 3 * coordinateWronskian D c 0 2 = c 2 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
    have h := w.map_sub (c 2 * coordinateWronskian D c 0 3) (c 0 * coordinateWronskian D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, h01Impl] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hMaxEqMapAdd_2 hpos) maxInProof_115)) zero_le
  have hd : ∀ i, w (coordinateWronskian D c i i) < P := fun i => by
    simp only [coordinateWronskian, sub_self, map_zero]; exact hPosOfMulPosRightIdentity
  have hs : ∀ i j, w (coordinateWronskian D c i j) < P → w (coordinateWronskian D c j i) < P := fun i j h => by
    rwa [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, w.map_neg]
  have hallImpl : ∀ i j : Fin 4, w (coordinateWronskian D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact matrixInProof_123 | exact hMaxEqMapAdd | exact hMaxEqMapAdd_2 | exact valueEqZero_94 | exact hlt | exact matrixInProof_157
      | exact hs 0 1 matrixInProof_123 | exact hs 0 2 hMaxEqMapAdd | exact hs 0 3 hMaxEqMapAdd_2 | exact hs 1 2 valueEqZero_94
      | exact hs 1 3 hlt | exact hs 2 3 matrixInProof_157
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ hallImpl q.1 q.2)

theorem powIdentity_1035 {F : Type} [Field F] (h u la A DA powIdentity_1226 powIdentity_1224 powIdentity_1225 E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((powIdentity_1226 * (-h⁻¹ ^ 2 * (la * h)) - powIdentity_1225 * (8 * A ^ 7 * DA)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * powIdentity_1226 + 8 * h ^ 7 * u * powIdentity_1224) * (la * h) -
          powIdentity_1224 * (h ^ 8 * (8 * A ^ 7 * DA) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * DA * (4 * (h * powIdentity_1225 + h⁻¹ * powIdentity_1224)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem addBound_628 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem subLeMax_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, equivPermLam_2 D δ b = 0 := fun b => by simp [equivPermLam_2, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have hLamLeA : lam D (existsFrameFlat c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : eighthPowerDifference c = 0 := by
      have e : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [eighthPowerDifference]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, eighthPowerDifference b = 0 → equivPermLam_2 D δ b = 0 := fun b hb => by simp [equivPermLam_2, hb]
    rw [h0 _ (hEquivPermIdentity_4 ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have listHeightLog : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : eighthPowerDifference c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [eighthPowerDifference]
    field_simp
    try ring
  have hMulIdentity_96 : eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerDifference]
    field_simp
    try ring
  have hEquivPermEqPow_3 : eighthPowerDifference c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerDifference]
    field_simp
  have e1 : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [equivPermLam_2, hMulIdentity_96, ← hbe]
    ring
  have e2 : equivPermLam_2 D δ (existsFrameFlat c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [equivPermLam_2, hEquivPermIdentity_4, hLamLeA]
    show eighthPowerDifference c * -lam D c * symbol D δ (eighthPowerDifference c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [hEquivPermEqPow_3, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have isHomogeneousTotalDegree_4 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, coordinateWronskian, smul_eq_mul]
    field_simp
    try ring
  have hPowIdentity_532 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hValuationEqOne : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := powBoundInProof_1482 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← hBallIdentity_2] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [hBallIdentity_2]
    ring
  have key := powIdentity_1035 (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E listHeightLog hu h2
  have hdiff : equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, hPowIdentity_532, hValuationEqOne, isHomogeneousTotalDegree_4, hδ, smul_eq_mul]
    try ring
  have hy := addBound_628 w δ hap (c 1 / c 3) listHeightLog
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have hZImpl : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 listHeightLog)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hZImpl)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem lamIdentity_135 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1)) :
    S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) ∧ S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c ∧ S.finsuppStrictBound (c 0 / c 1) = 1 ∧
      S.finsuppStrictBound (c 0 / c 1 - 1) = 1 ∧ S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.finsuppStrictBound (D (c 0 / c 1)) < S.finsuppStrictBound (lam D c) ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.finsuppStrictBound (lam D c) := by
  have hne0 : ∀ j, S.finsuppStrictBound (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have hMapDivIdentity : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) := by
    refine xEqY_66 (hne0 0) (hne0 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), h01Impl]
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  have hr : firstWronskianRatio D S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ∧
      scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    have h := hradImpl
    unfold ToMultisetCondition at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c * firstPairValuationRatio S.finsuppStrictBound c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (maxWronskianRatio D S.finsuppStrictBound c)
    have e : maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2 = maxWronskianRatio D S.finsuppStrictBound c * firstPairValuationRatio S.finsuppStrictBound c ^ 2 * maxWronskianRatio D S.finsuppStrictBound c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, hplImpl⟩ := powIdentity_429 D S.finsuppStrictBound c hc heq hem hMapDivIdentity hr.1 hnn
  have hN : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := h3 ▸ hne0 3
  have hM : S.finsuppStrictBound (c 1) ≠ 0 := hne0 1
  have hMaxIdentity_19 : firstPairValuationRatio S.finsuppStrictBound c = S.finsuppStrictBound (c 1) / maxCoordinateValuation S.finsuppStrictBound c := by rw [firstPairValuationRatio, hMapDivIdentity, max_self]
  have hA1 : S.finsuppStrictBound (c 0 / c 1) = 1 := by rw [map_div₀, hMapDivIdentity, div_self hM]
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound (c 1) ^ 8 := by
    have h := hnb
    rw [eighthPowerGapRatio, hMaxIdentity_19, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have tailInProof_5 : S.finsuppStrictBound ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
      simp only [eighthPowerDifference]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have hMatrixNeNe : S.finsuppStrictBound (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with hAEqAdd
    have hle : S.finsuppStrictBound (A - 1) ≤ 1 :=
      (S.finsuppStrictBound.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.finsuppStrictBound (A ^ k + 1) ≤ 1 := fun k =>
      (S.finsuppStrictBound.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.finsuppStrictBound ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have h8Impl : S.finsuppStrictBound (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.finsuppStrictBound (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [tailInProof_5] at h8Impl
    exact lt_irrefl _ h8Impl
  have hSymbol_15 : S.finsuppStrictBound (coordinateWronskian D c 3 1) = maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    rw [show coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 by simp only [coordinateWronskian]; ring, Valuation.map_neg, hplImpl]
  have hla : S.finsuppStrictBound (lam D c) =
      maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 / (S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c) := by
    rw [lam, map_div₀, map_mul, hSymbol_15, h3]
  have hD : D (c 0 / c 1) = -coordinateWronskian D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨hMapDivIdentity, h3, hA1, hMatrixNeNe, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, hMaxIdentity_19]
    field_simp
  · have e1 : S.finsuppStrictBound (coordinateWronskian D c 0 1) = firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
      rw [firstWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2
        = firstWronskianRatio D S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 2 / S.finsuppStrictBound (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [hMaxIdentity_19]
          field_simp
  · have e1 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, hMapDivIdentity, h3, hla]
    calc scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c)
        = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 *
            (maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c)) := mul_div_assoc _ _ _
      _ < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c *
            (maxCoordinateValuation S.finsuppStrictBound c ^ 3 / (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (c 1) * maxCoordinateValuation S.finsuppStrictBound c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [hMaxIdentity_19]
          field_simp

theorem lamIdentity_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, coordinateWronskian, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem ltOfLeOfLtZeroLeLt_5 {x y : Γ} (hx : x ≠ 0) (ho : primrecSucc x = primrecSucc y) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (logLeNatAbs x) (logLeNatAbs y) with h1 | h1 | h1
  · exact h1
  · exact absurd (xEqY_66 hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (xLtY_18 (x := y) (y := x) hx (Or.inr h1)).le)

theorem symbolLtLam {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (hLamNeZero : lam D c ≠ 0) (hA1 : S.finsuppStrictBound (c 0 / c 1) = 1)
    (hDA : S.finsuppStrictBound (D (c 0 / c 1)) < S.finsuppStrictBound (lam D c))
    (hmi : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.finsuppStrictBound (lam D c)) :
    S.finsuppStrictBound (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.finsuppStrictBound (lam D c) := by
  have hw2Impl : S.finsuppStrictBound 2 < 1 := (algebraMapMapOfNatLt_2 S d).2
  have hOneBound_37 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.finsuppStrictBound.map_mul]
    exact mul_le_one' hw2Impl.le hw2Impl.le
  have hPowEqU : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by
    rw [← S.finsuppStrictBound.map_mul]; norm_num
  have hByIdentity_558 : S.finsuppStrictBound 8 < 1 := by
    rw [hPowEqU]; exact lt_of_le_of_lt (mul_le_mul_left hOneBound_37 _) (by rw [one_mul]; exact hw2Impl)
  have hPowEqMatrix : S.finsuppStrictBound (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hLamNeZero
  have hADistinct_2 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have hAevalDistinct_3 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.finsuppStrictBound (D (c 1 / c 3) / (c 1 / c 3))) (S.finsuppStrictBound (D (c 0 / c 1) / (c 0 / c 1))) =
      S.finsuppStrictBound (lam D c) := by
    rw [lamIdentity_68 D c hc, S.finsuppStrictBound.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have finsuppSingle_53 : S.finsuppStrictBound 8 * S.finsuppStrictBound (lam D c) < S.finsuppStrictBound (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hPowEqMatrix) hByIdentity_558
  have hKC := symbolLeMax_7 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have hMulEqLeTrans_2 := symbolLeMax_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) hADistinct_2 hAevalDistinct_3
  rw [hmax] at hMulEqLeTrans_2
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        scaledDifferentialMinor D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.finsuppStrictBound (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.finsuppStrictBound 8 * S.finsuppStrictBound (lam D c) := by
    rw [S.finsuppStrictBound.map_mul, hPowEqU, mul_assoc]
    exact mul_le_mul_right hMulEqLeTrans_2 _
  rw [hsplit]
  refine lt_of_le_of_lt (S.finsuppStrictBound.map_add _ _) (max_lt ?_ (h3.trans_lt finsuppSingle_53))
  exact lt_of_le_of_lt (S.finsuppStrictBound.map_sub _ _) (max_lt (hKC.trans_lt finsuppSingle_53) hmi)


theorem lamLtX {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hLamNeZero : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact hClosedBallMembership hX'.symm
  have polynomialPadicAlgCl_2 := symbolLtLam S c hc d hLamNeZero hA1 hDA hmi
  have hB : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) hLamNeZero)
  have hE0 : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have hspImpl : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c) *
          S.finsuppStrictBound (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c) * S.finsuppStrictBound (lam D c) := by
      rw [← hX', ← S.finsuppStrictBound.map_mul]; ring_nf
    rw [hspImpl, hXs]
    exact mul_lt_mul_of_pos_left polynomialPadicAlgCl_2 (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr hClosedBallMembership
  have hNeInProof := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr h0
  have hlg := ltOfLeOfLtZeroLeLt_5 hNeInProof (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccEqZero_3]) hE0
  rw [← S.size d] at hlg
  exact xLtY_18 hClosedBallMembership (Or.inr hlg)

theorem lamIdentity_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    submoduleInProof_673 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [submoduleInProof_673, lam, coordinateWronskian, map_add, smul_eq_mul]
  field_simp
  ring

theorem ltTrichotomyAbsurdLt_2 {x X : Γ} (hx : x ≠ 0) (hClosedBallMembership : X ≠ 0) (ho : primrecSucc x = primrecSucc X)
    (h : x < X) : logLeNatAbs x < logLeNatAbs X := by
  rcases lt_trichotomy (logLeNatAbs x) (logLeNatAbs X) with hl | hl | hl
  · exact hl
  · exact absurd (xEqY_66 hx hClosedBallMembership hl ho) h.ne
  · exact absurd (xLtY_18 hx (Or.inr hl)) (not_lt.mpr h.le)


theorem lamIdentity_100 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (submoduleInProof_673 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (submoduleInProof_673 D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := lamIdentity_136 D c hc
  obtain ⟨-, -, hA1, isCoprimeAlgebraMap_2, hX', hDA, -⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with hAEqAdd
  set h := c 1 / c 3 with isLocalInProof
  set la := lam D c with lamInProof_122
  have hw2Impl : S.finsuppStrictBound 2 < 1 := (algebraMapMapOfNatLt_2 S d).2
  have step : ∀ x : F, S.finsuppStrictBound x = 1 → S.finsuppStrictBound (x + 2) = 1 := fun x hx => by
    rw [S.finsuppStrictBound.map_add_eq_of_lt_left (hx ▸ hw2Impl)]; exact hx
  have e1 : S.finsuppStrictBound (A + 1) = 1 := by
    have := step _ isCoprimeAlgebraMap_2; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.finsuppStrictBound (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.finsuppStrictBound.map_mul, isCoprimeAlgebraMap_2, e1, one_mul]
  have e3Impl : S.finsuppStrictBound (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.finsuppStrictBound.map_mul, e2, this, one_mul]
  have hM0Impl : S.finsuppStrictBound (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.finsuppStrictBound.map_mul, hX', e3Impl, mul_one]
  have hu : 0 < S.finsuppStrictBound la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.finsuppStrictBound (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.finsuppStrictBound (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.finsuppStrictBound.map_add _ _).trans (max_le ((S.finsuppStrictBound.map_add _ _).trans (max_le ?_ ?_))
      S.finsuppStrictBound.map_one.le)
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, hA1, one_pow, mul_one]; exact hw2Impl.le
    · exact hA1.le
  have hu2 : S.finsuppStrictBound 2 * S.finsuppStrictBound la ^ 2 < S.finsuppStrictBound la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) hw2Impl
  have hS : S.finsuppStrictBound (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.finsuppStrictBound la ^ 2 := by
    refine S.finsuppStrictBound.map_add_lt (S.finsuppStrictBound.map_add_lt ?_ ?_) ?_
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, S.finsuppStrictBound.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, S.finsuppStrictBound.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.finsuppStrictBound (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.finsuppStrictBound.map_pow la 2).symm) hH
  have hNeIdentity : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => hClosedBallMembership (by rw [← hM0Impl, h0, map_zero])
  have hSubmoduleIdentity_143 : submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      logLeNatAbs (S.w d (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < logLeNatAbs X := by
    by_cases he : submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact ltTrichotomyAbsurdLt_2 ((Valuation.ne_zero_iff _).mpr he) hClosedBallMembership (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccEqZero_3]) he0
  have hlt1 : S.w d (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply xLtY_18 hClosedBallMembership
    rcases hSubmoduleIdentity_143 with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨hlt1, ?_⟩
  have hlt2 : S.w d (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply xLtY_18 ((Valuation.ne_zero_iff _).mpr hNeIdentity)
    rcases hSubmoduleIdentity_143 with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), hM0Impl]; exact he
  rw [show submoduleInProof_673 D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (submoduleInProof_673 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left hlt2

theorem valueNeg_5 {x : Γ} (hx : x ≠ 0) (ho : primrecSucc x = 0) (h1 : x < 1) :
    logLeNatAbs x < 0 := by
  have hl1Impl : logLeNatAbs (1 : Γ) = 0 := by
    have := mulEqAdd_164 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have hPrimrecSuccIdentity : primrecSucc (1 : Γ) = 0 := by
    have := primrecSuccIdentity_216 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := absurdNotLeLe_2 hx h1.le
  rw [hl1Impl] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (xEqY_66 hx one_ne_zero (by rw [h, hl1Impl]) (by rw [ho, hPrimrecSuccIdentity]))
      h1.ne

theorem valueEqZero_1331 : logLeNatAbs (1 : Γ) = 0 := by
  have := mulEqAdd_164 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem lamLtMax {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (submoduleInProof_673 D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hI := (lamIdentity_100 S c X hc heq hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hradImpl hG d h01Impl hA).2
  obtain ⟨h2InProof_3, memComplSingletonIff⟩ := algebraMapMapOfNatLt_2 S d
  set A := c 0 / c 1 with hAEqAdd
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.finsuppStrictBound (2 : F) ≠ 0 := by
    intro h; rw [h] at memComplSingletonIff
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact ofMulPow_2 ((Valuation.zero_iff _).mp h)
  have hLogEqBy_38 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := valueNeg_5 hne2 (S.hPrimrecSuccEqZero 2) memComplSingletonIff
  have hd2Impl : S.w d (2 : F) ≠ 0 := by rw [h2InProof_3]; exact hne2
  have haddImpl : ∀ g : F, S.w d g ≠ 0 → logLeNatAbs (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact xLtY_18 hg (Or.inr (by rw [h2InProof_3, hl]; exact hLogEqBy_38))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : logLeNatAbs (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact valueEqZero_1331
  set u := S.w d (A - 1) with hu
  have hAddIdentity_134 : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact haddImpl _ hu0 hul
  have hPowIdentity_659 : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, hAddIdentity_134, sq]
  have hLeAddSelfIdentity : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have hPowIdentity_489 : logLeNatAbs (u ^ 2) = 0 := by
    rw [sq, mulEqAdd_164 hu0 hu0, hul]; simp
  have hPowIdentity_965 : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, haddImpl _ (by rw [hPowIdentity_659]; exact hLeAddSelfIdentity)
      (by rw [hPowIdentity_659]; exact hPowIdentity_489), hPowIdentity_659]
  have hPowIdentity_408 : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, hPowIdentity_659, hPowIdentity_965]
  set v := S.w d (A ^ 4 - 1) with hvImpl
  have hv0Impl : v ≠ 0 := by rw [hPowIdentity_408]; exact mul_ne_zero hLeAddSelfIdentity hLeAddSelfIdentity
  have hvl : logLeNatAbs v = 0 := by rw [hPowIdentity_408, mulEqAdd_164 hLeAddSelfIdentity hLeAddSelfIdentity, hPowIdentity_489]; simp
  have hv1 : v < 1 := by
    rw [hPowIdentity_408]
    have hu1 : u < 1 := hA
    have hPowEqPowLtOne_4 : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right hPowEqPowLtOne_4.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := hPowEqPowLtOne_4
  have hPowIdentity_752 : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact haddImpl _ hv0Impl hvl
  have tailInProof_5 : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, hPowIdentity_752]
  have hAevalGtElim : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact hClosedBallMembership hP.symm
  have hNatDegreeLeN : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr hAevalGtElim
  have hPl : logLeNatAbs (S.w d Q) = logLeNatAbs X := by rw [S.size d, hP]
  have hT : S.w d (submoduleInProof_673 D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (submoduleInProof_673 D c)) := by
    refine lt_max_of_lt_left (xLtY_18 hClosedBallMembership (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), hPowIdentity_659, mulEqAdd_164 hNatDegreeLeN (mul_ne_zero hd2Impl hLeAddSelfIdentity),
      mulEqAdd_164 hd2Impl hLeAddSelfIdentity, hPl, hPowIdentity_489, h2InProof_3]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (submoduleInProof_673 D c)) := by
    refine lt_max_of_lt_left (xLtY_18 hClosedBallMembership (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      mulEqAdd_164 hNatDegreeLeN (mul_ne_zero hd2Impl hd2Impl), mulEqAdd_164 hd2Impl hd2Impl, hPl, h2InProof_3]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (submoduleInProof_673 D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, tailInProof_5]
    have hvv : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr hv0Impl)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left hvv (zero_lt_iff.mpr hNatDegreeLeN)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem lamLtX_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hClosedBallMembership : X ≠ 0)
    (hA1 : S.finsuppStrictBound (c 0 / c 1) = 1) (hX' : S.finsuppStrictBound ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.finsuppStrictBound (D (c 0 / c 1)) < S.finsuppStrictBound (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr hClosedBallMembership
  have h8Impl : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hPowEqU : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr h8Impl
  have hMem_25 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hValuationDistinct_8 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hValuationIdentity_24 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.finsuppStrictBound 1 ≠ 0 := by rw [S.finsuppStrictBound.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have hl1Impl : logLeNatAbs (S.finsuppStrictBound 1) = 0 := by
    have e := mulEqAdd_164 hw01 hw01
    rw [← S.finsuppStrictBound.map_mul, one_mul] at e
    linarith
  have hl2Impl : logLeNatAbs (S.finsuppStrictBound 2) < logLeNatAbs (S.finsuppStrictBound 1) := by
    rcases (absurdNotLeLe_2 hValuationIdentity_24 (hs.le.trans_eq S.finsuppStrictBound.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := xEqY_66 hValuationIdentity_24 hw01 h (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      rw [S.finsuppStrictBound.map_one] at e
      exact hs.ne e
  have hLogEqLogNonneg_13 : logLeNatAbs (S.finsuppStrictBound 8) = 3 * logLeNatAbs (S.finsuppStrictBound 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul,
      mulEqAdd_164 (mul_ne_zero hValuationIdentity_24 hValuationIdentity_24) hValuationIdentity_24, mulEqAdd_164 hValuationIdentity_24 hValuationIdentity_24]
    ring
  have hSubmoduleSubfieldIdentity_2 : S.finsuppStrictBound g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : logLeNatAbs (S.finsuppStrictBound g) ≤ logLeNatAbs X := absurdNotLeLe_2 hValuationDistinct_8 hSubmoduleSubfieldIdentity_2
  refine xLtY_18 hClosedBallMembership (Or.inr ?_)
  rw [mulEqAdd_164 hPowEqU hMem_25, S.size, S.size, hLogEqLogNonneg_13]
  linarith

theorem subLtMax {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hClosedBallMembership : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound c ^ 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 2) (hradImpl : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (hG : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < X) (d : S.Dir) (h01Impl : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (equivPermLam_2 D (S.δ d) (existsFrameFlat c) - equivPermLam_2 D (S.δ d) c) < max X (S.w d (submoduleInProof_673 D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    lamIdentity_135 S c X hc heq hClosedBallMembership hem hnb hX hradImpl hG d h01Impl
  have hJImpl := lamLtMax S c X hc heq hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hradImpl hG d h01Impl hA
  refine lt_of_le_of_lt (subLeMax_44 D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hJImpl
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (lamLtX_2 S c X hClosedBallMembership hA1 hX' hDA d) (le_max_left _ _)

theorem powIdentityHdropLe (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) (hG : pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b < X) (s : Bool)
    (hs : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s b)) (hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (resultantIffRoots s b) = X ^ 2) (d : S.Dir)
    (hdrop : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8) :
    S.w d (submoduleInProof_673 D (resultantIffRoots s b)) ≤ X ∧ (S.w d (submoduleInProof_673 D (resultantIffRoots s b)) = X →
      S.w d (equivPermLam_2 D (S.δ d) b) = X ∧ S.w d (equivPermLam_2 D (S.δ d) (resultantIffRoots s b)) = X) := by
  obtain ⟨hNeInProof, hem, hnb, hX, -, -, symbolInProof_6, h01Impl, hA⟩ :=
    powIdentity_578 hC hT S a z X hz ha htop i b hb hIooIdentity hG s hs hz2 d hdrop
  have aevalElim_16 := algebraMapInProof_115 hC S a z hz ha i
  rw [← hb] at aevalElim_16
  have hAevalIdentity_110 : resultantIffRoots s b 0 ^ 8 + resultantIffRoots s b 3 ^ 8 = resultantIffRoots s b 1 ^ 8 + resultantIffRoots s b 2 ^ 8 := by
    cases s
    · simpa [resultantIffRoots] using aevalElim_16.eq
    · simp only [resultantIffRoots, ↓reduceIte, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -aevalElim_16.eq
  have hCoeffMemSubring : pairedWronskianRatio D S.finsuppStrictBound (resultantIffRoots s b) * maxWronskianRatio D S.finsuppStrictBound (resultantIffRoots s b) < X := by
    rw [(nonnegativeIdentity_29 D S.finsuppStrictBound b aevalElim_16.eq s).1, (nonnegativeIdentity_29 D S.finsuppStrictBound b aevalElim_16.eq s).2]
    exact hG
  have hClosedBallMembership : X ≠ 0 := htop.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := htop.1.2.1
  have hbc : b = resultantIffRoots s b ∨ b = existsFrameFlat (resultantIffRoots s b) := by
    cases s
    · left; simp [resultantIffRoots]
    · right; funext j; fin_cases j <;> rfl
  generalize resultantIffRoots s b = c at hNeInProof hem hnb hX symbolInProof_6 h01Impl hA hAevalIdentity_110 hCoeffMemSubring hs hbc ⊢
  have hbe : eighthPowerDifference c ≠ 0 := by
    intro h0
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
      rw [univSupInsertEq]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) le_sup_left
    have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
      rw [firstPairValuationRatio]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0)))
        (le_max_left _ _)).ne'
    rw [eighthPowerGapRatio, h0, map_zero, zero_div] at hnb
    exact hEmNeZero (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := algebraMapMapOfNatLt_2 S d
  have hw2Impl : S.w d 2 < 1 := two.1 ▸ two.2
  have powEqMul_2 := lamBound_62 hR D (S.w d) (S.δ d) hw2Impl (S.ap d) c hNeInProof hbe hA
  have traceEqMul := lamLtX S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have matrixInProof_172 := lamIdentity_100 S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have hAddEqFromBlocks := lamLtMax S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have kK := subLtMax S c X hNeInProof hAevalIdentity_110 hClosedBallMembership hPrimrecSuccEqZero_3 hem hnb hX hs hCoeffMemSubring d h01Impl hA
  have hle : X ≤ max X (S.w d (submoduleInProof_673 D c)) := le_max_left _ _
  have key : S.w d (equivPermLam_2 D (S.δ d) c - submoduleInProof_673 D c) < max X (S.w d (submoduleInProof_673 D c)) := by
    have e : equivPermLam_2 D (S.δ d) c - submoduleInProof_673 D c =
        (equivPermLam_2 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(submoduleInProof_673 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt powEqMul_2 hAddEqFromBlocks)
      (lt_of_lt_of_le traceEqMul hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le matrixInProof_172.1 hle
  have hsplit : ∀ y : F, y = submoduleInProof_673 D c + (y - submoduleInProof_673 D c) := fun y => by ring
  have isometryInProof_8 : S.w d (submoduleInProof_673 D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (equivPermLam_2 D (S.δ d) c) = S.w d (submoduleInProof_673 D c) := by
      rw [hsplit (equivPermLam_2 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ symbolInProof_6) (not_le.mpr hgt)
  refine ⟨isometryInProof_8, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (equivPermLam_2 D (S.δ d) c) = X := by
    rw [hsplit (equivPermLam_2 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : equivPermLam_2 D (S.δ d) (existsFrameFlat c) =
        equivPermLam_2 D (S.δ d) c + (equivPermLam_2 D (S.δ d) (existsFrameFlat c) - equivPermLam_2 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem maxIdentity_130 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem maxIdentityMaxCommEq_4 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_130, maxIdentity_130]
  simp [existsFrameFlat, max_comm]

theorem monotoneGt_4 (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem minIdentity_17 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    smallerPairValuationRatio w c = min (firstPairValuationRatio w c) (firstPairValuationRatio w (existsFrameFlat c)) := by
  unfold smallerPairValuationRatio firstPairValuationRatio
  rw [maxIdentityMaxCommEq_4]
  exact (monotoneGt_4 (maxCoordinateValuation w c)).map_min

theorem powBoundInProof_1931 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : eighthPowerGapRatio w c ≤ smallerPairValuationRatio w c ^ 8 := by
  have hpmImpl : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (eighthPowerDifference c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold eighthPowerDifference
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, hpmImpl]
  have h2 : w (eighthPowerDifference c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, hpmImpl]
  have h3 : w (eighthPowerDifference c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold eighthPowerGapRatio smallerPairValuationRatio
  rw [div_pow]
  exact monotoneGt_4 _ h3

theorem equivPermLinearCombinationEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    eighthPowerGapRatio w (resultantIffRoots s b) = eighthPowerGapRatio w b ∧ smallerPairValuationRatio w (resultantIffRoots s b) = smallerPairValuationRatio w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
      simp only [eighthPowerDifference, existsFrameFlat]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [resultantIffRoots, ite_true]
      unfold eighthPowerGapRatio
      rw [hbe, maxIdentityMaxCommEq_4]
    · simp only [resultantIffRoots, ite_true]
      rw [minIdentity_17, minIdentity_17 w b, min_comm]
      unfold firstPairValuationRatio
      rw [maxIdentityMaxCommEq_4, maxIdentityMaxCommEq_4]
      simp [existsFrameFlat]

theorem oneStrictBound_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : ToMultisetCondition D w δ c) (h : smallerPairValuationRatio w c ^ 8 ≤ eighthPowerGapRatio w c) : firstPairValuationRatio w c < 1 := by
  by_contra hgeImpl
  unfold ToMultisetCondition at hr
  rw [if_neg hgeImpl] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have hscImpl : smallerPairValuationRatio w c = 1 := by
    rw [minIdentity_17, hac]
    exact min_eq_right (not_lt.1 hgeImpl)
  rw [hscImpl, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem unfoldMinEqLeftEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = maxCoordinateValuation w c) : smallerPairValuationRatio w c = firstPairValuationRatio w c := by
  unfold smallerPairValuationRatio firstPairValuationRatio
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c := by rw [maxIdentity_130]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem algebraMapEqPow_4 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = evalEqZero_3 (algebraMap K F z) i a) (hfull : FullImpl D S.finsuppStrictBound S.δ0 b X)
    (hIooIdentity : smallerPairValuationRatio S.finsuppStrictBound b ^ 8 ≤ eighthPowerGapRatio S.finsuppStrictBound b) :
    ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (eighthPowerGapRatio (S.w d) b = smallerPairValuationRatio (S.w d) b ^ 8 ∨ S.w d (equivPermLam_2 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := hfull.1
  have hG := nonnegativeLtX_2 hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity
  have hI := xIdentity_154 hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity hG s hs hz2
  have hBallIdentity_4 : SubMatrixRelEqCases D b := by
    have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ ha (i, false)).1
    rw [hb]; exact this
  have hByIdentity_239 : SubMatrixRelEqCases D (resultantIffRoots s b) := by
    have := (hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ ha (i, s)).1
    rw [hb]; exact this
  have hCardBound_12 := fun w => equivPermLinearCombinationEq_2 w b hBallIdentity_4.eq s
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound (resultantIffRoots s b) < 1 :=
    oneStrictBound_47 D S.finsuppStrictBound S.δ0 _ hs (by rw [(hCardBound_12 _).1, (hCardBound_12 _).2]; exact hIooIdentity)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) ∧
      S.w d (resultantIffRoots s b 3) = maxCoordinateValuation (S.w d) (resultantIffRoots s b) ∧ smallerPairValuationRatio (S.w d) b = firstPairValuationRatio (S.w d) (resultantIffRoots s b) := by
    intro d
    have hsB : ToMultisetCondition D S.finsuppStrictBound S.δ0 (resultantIffRoots s (evalEqZero_3 (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := algebraMapInProof_140 hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss hEmNeZero] at hxi
    obtain ⟨h3, -⟩ := neZeroIffLtOfLtOfLeEq S (resultantIffRoots s b) hByIdentity_239.ne hByIdentity_239.eq hEmNeZero d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (hCardBound_12 _).2]
    exact unfoldMinEqLeftEq _ _ h3
  have hbound : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have hcaseImpl : ∀ d, ¬ eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8 → eighthPowerGapRatio (S.w d) b = smallerPairValuationRatio (S.w d) b ^ 8 ∧
      S.w d (submoduleInProof_673 D (resultantIffRoots s b)) ^ 2 ≤ xi2 D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : eighthPowerGapRatio (S.w d) b = smallerPairValuationRatio (S.w d) b ^ 8 :=
      le_antisymm (powBoundInProof_1931 _ b hBallIdentity_4.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, hscImpl⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (submoduleInProof_673 D (resultantIffRoots s b)) ^ 2 ≤ weightedWronskianRatio D (S.w d) (resultantIffRoots s b) :=
          powBoundInProof_1602 D (S.w d) _ hByIdentity_239.ne hw h3 (by rw [(hCardBound_12 _).1, he, hscImpl])
      _ ≤ maxNonnegative_3 D (S.w d) (S.δ d) (resultantIffRoots s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := valuationNeZeroIffEq_2 S (submoduleInProof_673 D (resultantIffRoots s b)) (fun d => by
    rw [hI]
    by_cases h : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8
    · exact (powIdentityHdropLe hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((hcaseImpl d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : eighthPowerGapRatio (S.w d) b < smallerPairValuationRatio (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := powIdentityHdropLe hR hC hT S a z X hz ha htop i b hb hfull hIooIdentity hG s hs hz2 d h
    obtain ⟨he1, he2Impl⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, hscImpl⟩ := hdir d
    rw [hxi]
    have hlt : eighthPowerGapRatio (S.w d) (resultantIffRoots s b) < firstPairValuationRatio (S.w d) (resultantIffRoots s b) ^ 8 := by
      rw [(hCardBound_12 _).1, ← hscImpl]; exact h
    unfold maxNonnegative_3
    rw [if_pos hlt, he2Impl]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := hcaseImpl d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end submoduleInProof_516

theorem submoduleInProof_516 : submoduleInProof_22 ForAllDataTopCondition_2 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i hfull
  refine ⟨htop.1.1, htop.1.2.1, hfull, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := hfull.1
  obtain ⟨-, s', hs', hxi, residueEqZero_2, -⟩ := submoduleInProof_516.algebraMapInProof_140 hC hT S a z hz ha i s hs d
  have key : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (eighthPowerGapRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) = smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) ^ 8 ∨
        S.w d (equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (eighthPowerGapRatio S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a)) (smallerPairValuationRatio S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := submoduleInProof_516.algebraMapEqPow_7 hR hC hT S a z X hz ha htop i _ rfl hfull h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact submoduleInProof_516.algebraMapEqPow_4 hR hC hT S a z X hz ha htop i _ rfl hfull h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← residueEqZero_2]; exact htop.2.2.2 d

end Arithmetic.FourTermEighthPowers
