import P.NumberFieldPolynomials.LocalValuationData.Local

noncomputable section

namespace ArithmeticImpl.FourTermEighthPowers

open Classical ArithmeticImpl.FourTermSeventhPowers ArithmeticImpl.PadicAlgClLexTheory IntermediateField

namespace submoduleInProof_372


theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (subgroupZMod_3 : primrecSucc x = primrecSucc y) (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at subgroupZMod_3 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem eqOrNeZeroLtIffLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.finsuppStrictBound y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := withZeroNeZeroIffExistsLt hx0 hy0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact xLtY hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem eRealLeDeg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * maxCoordinateValuation (S.w d) a ^ k ≤ e d ∧ S.finsuppStrictBound (g - H) < S.finsuppStrictBound g) :
    ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := eqOrNeZeroLtIffLt S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem univEqMax_6 {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem oneIdentity_198 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem finCasesMaxCommEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation v (equivPermLam k c) = maxCoordinateValuation v c := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat, maxCoordinateValuation, univEqMax_6, max_comm, max_left_comm]

theorem oneIdentityMaxIdentityEq {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : maxCoordinateValuation v (subMemSubmodule a ζ q) = maxCoordinateValuation v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, maxCoordinateValuation, univEqMax_6, hζ, max_comm, max_left_comm]

def equivPerm_51 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = maxCoordinateValuation v c then equivPerm_6 D δ c else if v (c 2) = maxCoordinateValuation v c then equivPerm_8 D δ c
  else equivPerm_8 D δ ![c 0, c 2, c 1, c 3]

theorem derivativeEqEquivPerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : derivativeInProof_2 D v δ c = maxCoordinateValuation v c * v (equivPerm_51 D v δ c) := by
  unfold derivativeInProof_2 equivPerm_51; split_ifs <;> rfl

theorem univSupEqDerivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, univSup_4 D v δ c = derivativeInProof_2 D v δ (equivPermLam k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => derivativeInProof_2 D v δ (equivPermLam k c))
  exact ⟨k, hk⟩


theorem primrecSuccBound_7 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (h : x ≤ y) :
    primrecSucc y ≤ primrecSucc x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem xEqY_72 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem leSupMemUnivLe_10 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ maxCoordinateValuation v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem powIdentity_673 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (primesInProof_23 : E < S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hle : ∀ d, e d ≤ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hform : ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir) :
    S.w d (a i) = maxCoordinateValuation (S.w d) a ∧ e d = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := by
  have inlInr : S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le primesInProof_23)
  have hg : g ≠ 0 := by
    rintro rfl
    exact inlInr (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.finsuppStrictBound (g * a i ^ k) = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := by rw [map_mul, map_pow, hi]
  have hPrimrecSuccIdentity_6 : primrecSucc (S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k) = 0 := by rw [← hw0]; exact S.hPrimrecSuccEqZero _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * maxCoordinateValuation (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (leSupMemUnivLe_10 _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := fun d =>
    le_trans (hM d) (le_trans (hform d) (max_le (hle d) primesInProof_23.le))
  have hpos : ∀ d, 0 ≤ primrecSucc (S.w d (g * a i ^ k)) := by
    intro d
    have h := primrecSuccBound_7 ((Valuation.ne_zero_iff _).mpr hgi) inlInr
      (by rw [S.size, hw0]) (hP d)
    rwa [hPrimrecSuccIdentity_6] at h
  have hzeroImpl : ∀ d, primrecSucc (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra hNeInProof
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using hNeInProof
    exact hNeInProof ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k :=
    xEqY_72 ((Valuation.ne_zero_iff _).mpr hgi) inlInr (by rw [S.size, hw0])
      (by rw [hzeroImpl, hPrimrecSuccIdentity_6])
  have hMN : S.w d g * maxCoordinateValuation (S.w d) a ^ k = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k :=
    le_antisymm (le_trans (hform d) (max_le (hle d) primesInProof_23.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (leSupMemUnivLe_10 _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * maxCoordinateValuation (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := hform d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr primesInProof_23)

theorem powIdentity_530 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : primrecSucc E = 0) (primesInProof_23 : E < S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hle : ∀ d, e d ≤ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k)
    (hform : ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (e d) E) :
    ¬ MatrixAlgCondition S a ∧ ∀ d, e d = S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (powIdentity_673 S a ha e E g k hk primesInProof_23 hle hform i hi d).1]
      exact div_le_one_of_le₀ (leSupMemUnivLe_10 _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    exact (powIdentity_673 S a ha e E g k hk primesInProof_23 hle hform i hi.symm d).2

theorem subEqSuccAbove {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        coordinateWronskian D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem powBoundInProof_1536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (coordinateWronskian D a i j) ≤ maxWronskianRatio D v a * maxCoordinateValuation v a ^ 2 := by
  by_cases h0 : maxCoordinateValuation v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ maxCoordinateValuation v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [coordinateWronskian, ha]
  · rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem mulLePow_129 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * coordinateWronskian D a j l) ≤ v 2 * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ maxCoordinateValuation v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (coordinateWronskian D a j l)
      ≤ (v 2 * maxCoordinateValuation v a) * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (powBoundInProof_1536 D v a j l)
    _ = v 2 * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem subLePow_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k) ≤ v 8 * (maxWronskianRatio D v a * maxCoordinateValuation v a ^ 3) := by
  rw [subEqSuccAbove D δ δ' φ a k, Valuation.map_mul]
  have h8Impl : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [h8Impl, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (mulLePow_129 D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact mulLePow_129 D v δ δ' φ a h _ _ _

theorem existsMemEqSupUniv {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : SubMatrixRelEqCases D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < maxCoordinateValuation v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : maxCoordinateValuation v a = v (a k) := hk
  have hkj : k = j := by
    by_contra hNeInProof
    exact lt_irrefl _ (hN ▸ h k hNeInProof)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem unfoldDivLtOneLt {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < maxCoordinateValuation v a) (q : Fin 3 × Bool) (hq : firstPairValuationRatio v (subMemSubmodule a ζ q) < 1) :
    v (subMemSubmodule a ζ q 0) < maxCoordinateValuation v a ∧ v (subMemSubmodule a ζ q 1) < maxCoordinateValuation v a := by
  unfold firstPairValuationRatio at hq
  rw [oneIdentityMaxIdentityEq v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem qIdentity_44 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (q q' : Fin 3 × Bool) (hq : firstPairValuationRatio v (subMemSubmodule a ζ q) < 1) (hq' : firstPairValuationRatio v (subMemSubmodule a ζ q') < 1) : q = q' := by
  have hz := oneIdentity_198 v hζ
  have hN : 0 < maxCoordinateValuation v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := unfoldDivLtOneLt v a hz hN q hq
  have h' := unfoldDivLtOneLt v a hz hN q' hq'
  have key := existsMemEqSupUniv v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem charZeroInProof_11 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem oneBound_314 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem powEqEquivPerm_9 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * coordinateWronskian D a 2 3 - a 0 ^ 7 * a 3 * coordinateWronskian D a 0 1 = eighthPowerDifference a * coordinateWronskian D a 1 3 := by
  have := charZeroInProof_11 (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at hD
    linear_combination hD
  simp only [coordinateWronskian, eighthPowerDifference]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem subLtOne_52 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (oneBound_314 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem epsEq_3 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation v (existsFrameFlat c) = maxCoordinateValuation v c := by
  simpa [equivPermLam] using finCasesMaxCommEq v c 2

theorem nonnegativeIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    pairedWronskianRatio D v (existsFrameFlat c) = pairedWronskianRatio D v c := by
  simp only [pairedWronskianRatio, epsEq_3]
  rw [max_comm]
  rfl

theorem finCasesLeAntisymmEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    maxWronskianRatio D v (existsFrameFlat c) = maxWronskianRatio D v c := by
  have h : ∀ i j, coordinateWronskian D (existsFrameFlat c) i j = coordinateWronskian D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [maxWronskianRatio, epsEq_3]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : coordinateWronskian D c q.1 q.2 = coordinateWronskian D (existsFrameFlat c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem xEqY_70 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem charZeroTwoNeZeroEq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have := charZeroInProof_11 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply xEqY_70 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.hPrimrecSuccEqZero, e, S.const]

theorem epsEqEq {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    maxCoordinateValuation v (resultantIffRoots s c) = maxCoordinateValuation v c := by
  cases s <;> simp [resultantIffRoots, epsEq_3]

theorem nonnegativeIdentity_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    pairedWronskianRatio D v (resultantIffRoots s c) = pairedWronskianRatio D v c := by
  cases s <;> simp [resultantIffRoots, nonnegativeIdentity_9]

theorem epsEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    maxWronskianRatio D v (resultantIffRoots s c) = maxWronskianRatio D v c := by
  cases s <;> simp [resultantIffRoots, finCasesLeAntisymmEq]

theorem algebraMapIdentity_576 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ∧
      padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [charZeroTwoNeZeroEq]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem powLeNonnegative_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = maxCoordinateValuation v c) (p : F) (hp : p = coordinateWronskian D c 0 1 ∨ p = coordinateWronskian D c 2 3) (i i' : Fin 4) :
    v (p * coordinateWronskian D c i i' / c j ^ 6) * maxCoordinateValuation v c ^ 2 ≤ pairedWronskianRatio D v c * maxWronskianRatio D v c := by
  by_cases h0 : maxCoordinateValuation v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (coordinateWronskian D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * coordinateWronskian D c i i' / c j ^ 6) * maxCoordinateValuation v c ^ 2 =
      v p * v (coordinateWronskian D c i i') / (maxCoordinateValuation v c ^ 2 * maxCoordinateValuation v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, pairedWronskianRatio, maxWronskianRatio, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem valuationMaxEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) :
    S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c ∧ ∀ d, S.w d (c 3) = maxCoordinateValuation (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have hPowEqBy_527 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ h01Impl) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
    have e := hn S.finsuppStrictBound
    rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at h01Impl
      exact absurd h01Impl (lt_irrefl _)
  have h23 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have e : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) = S.finsuppStrictBound (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e3Impl : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, e3Impl] at hPowEqBy_527
      exact lt_irrefl _ hPowEqBy_527
    · have e : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) = S.finsuppStrictBound (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at hPowEqBy_527
      exact lt_irrefl _ hPowEqBy_527
  have h3 : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hm, h23, max_self]
  have hOneIdentity_14 : (0 : Γ) < S.finsuppStrictBound (c 3) := (Valuation.pos_iff _).mpr hc3
  have hSubalgebraEqPowNonneg : S.finsuppStrictBound ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos hOneIdentity_14 8), h3]
    exact hPowEqBy_527
  have valuationAlgebraMap_5 := subLtOne_52 S.finsuppStrictBound S.small (c 2 / c 3) hSubalgebraEqPowNonneg
  have hlt : S.finsuppStrictBound (c 2 - c 3) < S.finsuppStrictBound (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.finsuppStrictBound (c 3) * S.finsuppStrictBound (c 2 / c 3 - 1) < S.finsuppStrictBound (c 3) * 1 :=
          mul_lt_mul_of_pos_left valuationAlgebraMap_5 hOneIdentity_14
      _ = S.finsuppStrictBound (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have epsInProof_12 : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_left _ _) (h01Impl.trans_eq h3.symm)) d
  have lamInProof_83 : S.w d (c 1) < S.w d (c 3) :=
    eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_right _ _) (h01Impl.trans_eq h3.symm)) d
  rw [hn, epsInProof_12, max_self, max_eq_right (max_le h0d.le lamInProof_83.le)]

theorem powEqAlgebraMap_11 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
    (g : F) (hg0 : S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 2 =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 2 ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q))
    (hnd : ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) →
      ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
          maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤
        max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) (S.finsuppStrictBound 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤
        max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, maxCoordinateValuation v a = maxCoordinateValuation v (subMemSubmodule a (algebraMap K F z) q) :=
    fun v => (oneIdentityMaxIdentityEq v a (oneIdentity_198 v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [residueEqZero_2, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, hInsertNotMem, hend⟩ := algebraMapIdentity_576 hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [hend, maxNonnegativeNonnegative]
  split_ifs with algebraMapInProof_156
  · have hnn : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) =
        pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := by
      have e : subMemSubmodule a (algebraMap K F z) (q.1, s) = resultantIffRoots s (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
      have e' : subMemSubmodule a (algebraMap K F z) q = resultantIffRoots q.2 (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
      rw [e, e', nonnegativeIdentity_32, epsEq, nonnegativeIdentity_32, epsEq]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s hInsertNotMem algebraMapInProof_156)

theorem powEqNonnegative_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (j : Fin 4)
    (hj0 : S.finsuppStrictBound (c j) = maxCoordinateValuation S.finsuppStrictBound c) (hjd : ∀ d, S.w d (c j) = maxCoordinateValuation (S.w d) c) :
    ∃ g : F, S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound c ^ 2 = pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) c ^ 2 ≤ pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c := by
  obtain ⟨p, hp, hpvImpl⟩ : ∃ p, (p = coordinateWronskian D c 0 1 ∨ p = coordinateWronskian D c 2 3) ∧
      S.finsuppStrictBound p = max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) := by
    rcases le_total (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  refine ⟨p * coordinateWronskian D c r.1 r.2 / c j ^ 6, ?_,
    fun d => powLeNonnegative_6 D (S.w d) c j (hjd d) p hp r.1 r.2⟩
  have h0 : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [pairedWronskianRatio, maxWronskianRatio, hr, ← hpvImpl, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem powLtOne_19 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem subStrictBound_13 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have hvImpl : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h hvImpl
    _ = v y := mul_one _

theorem subIdentity_338 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have minpolyInProof_4 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans minpolyInProof_4, minpolyInProof_4, subLtOne_52 v h2 _ ?_⟩
  have hvImpl : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos hvImpl 8), minpolyInProof_4]
  exact hb

theorem powStrictBound_157 {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := powLtOne_19 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem mulLtNonnegative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : firstPairValuationRatio w c = 1)
    (hE : 0 < maxWronskianRatio D w c) (h2 : 0 < w 2)
    (hX : maxNonnegative_3 D w δ c ≤ X ^ 2) (hbig : w 2 * X < pairedWronskianRatio D w c * maxWronskianRatio D w c)
    (algebraMapInProof_156 : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    eighthPowerGapRatio w c * maxWronskianRatio D w c < pairedWronskianRatio D w c := by
  have hpos : weightedWronskianRatio D w c ≤ maxNonnegative_3 D w δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at algebraMapInProof_156
  simp only [weightedWronskianRatio, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (eighthPowerGapRatio w c) (w 4) with hb | hb
  · have hOrderBound : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ hOrderBound] at hpos
    have h1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 < (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 := by
      calc maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤ maxNonnegative_3 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 := pow_lt_pow_left₀ hbig zero_le' (by norm_num)
    have e1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 = (eighthPowerGapRatio w c * maxWronskianRatio D w c) ^ 2 * maxWronskianRatio D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (pairedWronskianRatio D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have hb0Impl : 0 < eighthPowerGapRatio w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ hb0Impl] at hpos
    have : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 < maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by
      calc maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤ maxNonnegative_3 D w δ c * eighthPowerGapRatio w c := hpos
        _ ≤ (w 2 * maxWronskianRatio D w c ^ 2) ^ 2 * eighthPowerGapRatio w c := mul_le_mul_left algebraMapInProof_156 _
        _ = w 4 * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by rw [mul_pow, h4, ← pow_mul]
        _ < eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
            refine mul_lt_mul_of_pos_right ?_ hb0Impl
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by rw [mul_comm (eighthPowerGapRatio w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem powEqNonnegative {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c = 1) (symbolInProof_4 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c < 1)
    (hlt : eighthPowerGapRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < pairedWronskianRatio D S.finsuppStrictBound c) :
    ∃ g : F, S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound c ^ 2 = pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) c ^ 2 ≤ pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have inlInr : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm inlInr)
  rw [firstPairValuationRatio, hN] at hem
  rw [firstPairValuationRatio, epsEq_3, hN] at symbolInProof_4
  have e0 : existsFrameFlat c 0 = c 2 := rfl
  have e1 : existsFrameFlat c 1 = c 3 := rfl
  rw [e0, e1] at symbolInProof_4
  rw [eighthPowerGapRatio, hN] at hnb
  have hMaxEqDivLtOne : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = N := (div_eq_one_iff_eq inlInr).mp hem
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = N := (div_eq_one_iff_eq inlInr).mp symbolInProof_4
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := (div_lt_one₀ (pow_pos hNLeP 8)).mp hnb
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, hLogEqBy_13, hLtOfLtOfLeIdentity_7⟩ := subIdentity_338 S.finsuppStrictBound S.small (c 0) (c 1) N hc1 hMaxEqDivLtOne hbe
  obtain ⟨-, hPowEqExp, hValuationSubringEqMul_2⟩ :=
    subIdentity_338 S.finsuppStrictBound S.small (c 2) (c 3) N hc3 hMaxEqDivEqOneIffEq (by rw [hSubEqMvPolynomial]; exact hbe)
  have hPowBound_94 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1) := (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hsup : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := lt_of_lt_of_le hPowBound_94 (hsup 0 1)
  obtain ⟨m, hMEqAdd⟩ : ∃ m, max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = m := ⟨_, rfl⟩
  have hArithmeticEqLeMaxLeft : S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ m := hMEqAdd ▸ le_max_left _ _
  have hLeMaxRightIdentity_25 : S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ m := hMEqAdd ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le hPowBound_94 hArithmeticEqLeMaxLeft
  have hkeyImpl : S.finsuppStrictBound (eighthPowerDifference c) * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) < m * N ^ 8 := by
    rw [eighthPowerGapRatio, maxWronskianRatio, pairedWronskianRatio, hN, hr, hMEqAdd, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos hNLeP 8)
      (pow_pos hNLeP 2)) (pow_pos hNLeP 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.finsuppStrictBound (eighthPowerDifference c * coordinateWronskian D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hkeyImpl
  have t2 := powStrictBound_157 S.finsuppStrictBound (c 1) (c 3) (c 2) (coordinateWronskian D c 2 3) N m hLogEqBy_13 hPowEqExp hc3 hLeMaxRightIdentity_25 hm hNLeP hValuationSubringEqMul_2
  have t3Impl := powStrictBound_157 S.finsuppStrictBound (c 3) (c 1) (c 0) (coordinateWronskian D c 0 1) N m hPowEqExp hLogEqBy_13 hc1 hArithmeticEqLeMaxLeft hm hNLeP hLtOfLtOfLeIdentity_7
  have hidImpl : c 1 * c 3 * (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) =
      eighthPowerDifference c * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * coordinateWronskian D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination powEqEquivPerm_9 D c hc.eq
  have hdiff : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.finsuppStrictBound (Valuation.map_sub_lt S.finsuppStrictBound t1 t2) t3Impl
    rw [← hidImpl, Valuation.map_mul, Valuation.map_mul, hLogEqBy_13, hPowEqExp] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have hvImpl : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m ∧ S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by
    rcases lt_trichotomy (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) with h | h | h
    · exfalso
      have hMaxEqRightIdentity : S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by rw [← hMEqAdd, max_eq_right h.le]
      have hlt2 : S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) < S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt2, Valuation.map_mul, map_pow, hPowEqExp, hMaxEqRightIdentity,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have hmxImpl : max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← hMEqAdd, hmxImpl], by rw [← h, ← hMEqAdd, hmxImpl]⟩
    · exfalso
      have hMaxEqLeftIdentity_3 : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m := by rw [← hMEqAdd, max_eq_left h.le]
      have hlt2 : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) < S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt2, Valuation.map_mul, map_pow, hLogEqBy_13, hMaxEqLeftIdentity_3,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.finsuppStrictBound (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6) =
      m * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hPowEqExp, hvImpl.1]
  have hgg : S.finsuppStrictBound (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6 - coordinateWronskian D c 2 3 * coordinateWronskian D c r.1 r.2 / c 1 ^ 6)
      < S.finsuppStrictBound (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6) := by
    have e : coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6 - coordinateWronskian D c 2 3 * coordinateWronskian D c r.1 r.2 / c 1 ^ 6 =
        coordinateWronskian D c r.1 r.2 * (c 1 ^ 6 * coordinateWronskian D c 0 1 - c 3 ^ 6 * coordinateWronskian D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, hLogEqBy_13, hPowEqExp,
      div_lt_div_iff₀ (mul_pos (pow_pos hNLeP 6) (pow_pos hNLeP 6)) (pow_pos hNLeP 6)]
    calc S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) * S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) * N ^ 6
        < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos hNLeP 6)
      _ = m * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, pairedWronskianRatio, maxWronskianRatio, hN, hr, hMEqAdd, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ inlInr) (mul_ne_zero (pow_ne_zero _ inlInr) (pow_ne_zero _ inlInr))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have symbolInProof_5 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc1 hLtOfLtOfLeIdentity_7) d)
    have symbolInProof_8 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc3 hValuationSubringEqMul_2) d)
    have hnd : maxCoordinateValuation (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, symbolInProof_5, symbolInProof_8, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = maxCoordinateValuation (S.w d) c := by rw [hnd, max_eq_right h]
      exact powLeNonnegative_6 D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = maxCoordinateValuation (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := powLeNonnegative_6 D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (coordinateWronskian D c 2 3 * coordinateWronskian D c r.1 r.2 / c 1 ^ 6) =
          S.w d (coordinateWronskian D c 0 1 * coordinateWronskian D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact eqOrNeZeroLtIffLt S hgg d)
      rw [← he]
      exact hb

theorem powEqAlgebraMap_14 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
    (hnd : ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) →
      ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
          maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤
        max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) (S.finsuppStrictBound 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤
        max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValueNonneg_47 := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := hValueNonneg_47.1
  have hform : ∃ g : F, S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 2 =
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 2 ≤
        pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := by
    by_cases hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
    · obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S _ hscImpl hem
      exact powEqNonnegative_2 S _ hscImpl 3 h3 hD3EqAdd
    · have hq' := hq
      rw [ToMultisetCondition, if_neg hem] at hq'
      obtain ⟨valuationCondition_95, hnb, -, -⟩ := hq'
      have hn0Impl : 0 < maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) := by
        rw [maxCoordinateValuation, univEqMax_6]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [firstPairValuationRatio, div_le_one₀ hn0Impl, maxCoordinateValuation, univEqMax_6]
        exact le_max_left _ _
      have hE : 0 < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) := by
        rw [maxWronskianRatio]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.atTopAlgebraMap 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.finsuppStrictBound (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos hn0Impl 2)
      have h2 : (0 : Γ) < S.finsuppStrictBound 2 := by
        have := charZeroInProof_11 (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (hValueNonneg_47.2 hq).1]
        exact hB.2.2.1
      have hlt := mulLtNonnegative D S.finsuppStrictBound S.δ0 _ X hUnfoldIdentity_7 hE h2 hX (residueEqZero_2 ▸ hbig) algebraMapInProof_156
      exact powEqNonnegative S _ hscImpl hUnfoldIdentity_7 valuationCondition_95 hnb hlt
  obtain ⟨g, hg0, hgd⟩ := hform
  exact powEqAlgebraMap_11 hC hT K F D S a z X hz hs q hq residueEqZero_2 g hg0 hgd hnd

namespace OfLexInjMaxMulMulLeftTheory

theorem mulEqAdd_125 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem primrecSuccIdentity_87 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem withZeroNeZeroIffExistsEq_11 {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem primrecSuccIdentity_154 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem powEqMul_61 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [logLeNatAbs]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_125 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem ltOfLtOfLeZeroLtIffLe_6 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem primrecSuccEqZero_157 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [primrecSucc]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_87 h0 h1, hx, hy, add_zero]

theorem primrecSuccEqZero_137 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine primrecSuccEqZero_157 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_154 h1, hy, neg_zero]

theorem primrecSuccEqZero_121 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [primrecSucc]
    rfl
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_157 ih hx

theorem primrecSuccEqZero_155 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_28 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, primrecSucc (f i) = 0) : primrecSucc (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show primrecSucc ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [primrecSucc]
  | insert b s hb ih => rw [Finset.sup_insert]; exact primrecSuccEqZero_155 (h b) ih

theorem mulIdentity_911 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ logLeNatAbs (x * y) = logLeNatAbs (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [mulEqAdd_125 h0 h1,
    mulEqAdd_125 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem iffDivEqMulInvMulIdentity {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine mulIdentity_911 hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [withZeroNeZeroIffExistsEq_11 h1, withZeroNeZeroIffExistsEq_11 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem powIdentity_849 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ logLeNatAbs (x ^ n) = logLeNatAbs (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact mulIdentity_911 ih hx

theorem maxIdentity_271 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0Impl) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → logLeNatAbs u = logLeNatAbs u' → logLeNatAbs v = logLeNatAbs v' →
      u ≤ v → logLeNatAbs (max u v) = logLeNatAbs (max u' v') := by
    intro u v u' v' hu hvImpl hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := ltOfLtOfLeZeroLtIffLe_6 hu huv
      have a2 := ltOfLtOfLeZeroLtIffLe_6 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 h0Impl h1Impl hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 h1Impl h0Impl hy.2 hx.2 h

theorem supIdentity_23 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ logLeNatAbs (f i) = logLeNatAbs (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxIdentity_271 (h b) ih

theorem powIdentity_1051 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (v' g))
    (c : Fin 4 → F) :
    (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2 = 0 ↔ v' 2 * (firstPairValuationRatio v' c * maxWronskianRatio D v' c) ^ 2 = 0) ∧
      logLeNatAbs (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) = logLeNatAbs (v' 2 * (firstPairValuationRatio v' c * maxWronskianRatio D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ logLeNatAbs (v g) = logLeNatAbs (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hvImpl g⟩
  have hn : (maxCoordinateValuation v c = 0 ↔ maxCoordinateValuation v' c = 0) ∧ logLeNatAbs (maxCoordinateValuation v c) = logLeNatAbs (maxCoordinateValuation v' c) := by
    unfold maxCoordinateValuation; exact supIdentity_23 _ _ _ fun i => hs (c i)
  have he : (firstPairValuationRatio v c = 0 ↔ firstPairValuationRatio v' c = 0) ∧ logLeNatAbs (firstPairValuationRatio v c) = logLeNatAbs (firstPairValuationRatio v' c) := by
    unfold firstPairValuationRatio; exact iffDivEqMulInvMulIdentity (maxIdentity_271 (hs _) (hs _)) hn
  have hp : (maxWronskianRatio D v c = 0 ↔ maxWronskianRatio D v' c = 0) ∧ logLeNatAbs (maxWronskianRatio D v c) = logLeNatAbs (maxWronskianRatio D v' c) := by
    unfold maxWronskianRatio
    exact iffDivEqMulInvMulIdentity (supIdentity_23 _ _ _ fun q => hs _)
      (powIdentity_849 hn 2)
  exact mulIdentity_911 (hs 2) (powIdentity_849 (mulIdentity_911 he hp) 2)

theorem primrecSuccEqZero_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (hvImpl : ∀ g, primrecSucc (v g) = 0) (c : Fin 4 → F) :
    primrecSucc (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) = 0 := by
  have hn : primrecSucc (maxCoordinateValuation v c) = 0 := by unfold maxCoordinateValuation; exact primrecSuccEqZero_28 _ _ fun i => hvImpl (c i)
  have he : primrecSucc (firstPairValuationRatio v c) = 0 := by
    unfold firstPairValuationRatio; exact primrecSuccEqZero_137 (primrecSuccEqZero_155 (hvImpl _) (hvImpl _)) hn
  have hp : primrecSucc (maxWronskianRatio D v c) = 0 := by
    unfold maxWronskianRatio
    exact primrecSuccEqZero_137 (primrecSuccEqZero_28 _ _ fun q => hvImpl _)
      (primrecSuccEqZero_121 hn 2)
  exact primrecSuccEqZero_157 (hvImpl 2) (primrecSuccEqZero_121 (primrecSuccEqZero_157 he hp) 2)

theorem cIdentity_78 {F : Type} (c : Fin 4 → F) : existsFrameFlat (existsFrameFlat c) = c := by
  funext i; fin_cases i <;> rfl

theorem cIdentityEq_2 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : subMemSubmodule a ζ (q.1, s) = existsFrameFlat (subMemSubmodule a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show evalEqZero_3 ζ i a = existsFrameFlat (existsFrameFlat (evalEqZero_3 ζ i a))
    rw [cIdentity_78]

theorem valuationMaxEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (hscImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ q)) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q)) (d : S.Dir) (s : Bool)
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ (q.1, s))) :
    firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (q.1, s)) = firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [cIdentityEq_2 a ζ q s hs] at hInsertNotMem ⊢
  set c := subMemSubmodule a ζ q with hCEqAdd
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound c < 1
  · exfalso
    obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S c hscImpl hem
    have hOneIdentity_14 : (0 : Γ) < S.finsuppStrictBound (c 3) := (Valuation.pos_iff _).mpr (hscImpl.ne 3)
    have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < S.finsuppStrictBound (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ hOneIdentity_14)).mp hem
    have hd0Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_left _ _) h01Impl) d
    have hd1Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_right _ _) h01Impl) d
    have hpd : (0 : Γ) < maxCoordinateValuation (S.w d) c := by
      rw [← hD3EqAdd d]; exact (Valuation.pos_iff _).mpr (hscImpl.ne 3)
    have hEps : firstPairValuationRatio (S.w d) (existsFrameFlat c) = 1 := by
      rw [firstPairValuationRatio, epsEq_3]
      show max (S.w d (c 2)) (S.w d (c 3)) / maxCoordinateValuation (S.w d) c = 1
      rw [hD3EqAdd d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [ToMultisetCondition, if_neg (by rw [hEps]; exact lt_irrefl 1), cIdentity_78] at hInsertNotMem
    have hlt : firstPairValuationRatio (S.w d) c < 1 := by
      rw [firstPairValuationRatio, div_lt_one₀ hpd, ← hD3EqAdd d]
      exact max_lt hd0Impl hd1Impl
    exact absurd hInsertNotMem.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [ToMultisetCondition, if_neg hem] at hq'
    have hn0Impl : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [firstPairValuationRatio, div_le_one₀ hn0Impl, hn]
      exact le_max_left _ _
    rw [hq'.1, hUnfoldIdentity_7]

theorem algebraMapLeX_3 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2InProof_3 : S.w d 2 < 1 := by rw [charZeroTwoNeZeroEq]; exact S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := hC0Impl.1
  have hx0 := (hC0Impl.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ hs (q.1, s)).2 hInsertNotMem).1
  obtain ⟨hne0, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨hHTInProof_11, hlg, -⟩ := hT' d
  obtain ⟨hClosedBallMembership, hPrimrecSuccEqHflat, hB0, -⟩ := hB
  have hem := valuationMaxEq S a _ q hscImpl hq d s hInsertNotMem
  have hep : maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, s)) =
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) := by
    have e : subMemSubmodule a (algebraMap K F z) (q.1, s) = resultantIffRoots s (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
    have e' : subMemSubmodule a (algebraMap K F z) q = resultantIffRoots q.2 (evalEqZero_3 (algebraMap K F z) q.1 a) := rfl
    rw [e, e', epsEq, epsEq]
  have mvPolynomialInProof_1025 := powIdentity_1051 D (S.w d) S.finsuppStrictBound (S.size d)
    (subMemSubmodule a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at mvPolynomialInProof_1025
  have subgroupZMod_3 := primrecSuccEqZero_61 D S.finsuppStrictBound S.hPrimrecSuccEqZero (subMemSubmodule a (algebraMap K F z) q)
  by_cases hb0Impl : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2 = 0
  · rw [hb0Impl]; exact zero_le'
  have hbdImpl := fun h => hb0Impl (mvPolynomialInProof_1025.1.mp h)
  have h1 := ltOfLtOfLeZeroLtIffLe_6 (pow_ne_zero 2 hbdImpl) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, powEqMul_61 hbdImpl, mvPolynomialInProof_1025.2] at h1
  have h3 := ltOfLtOfLeZeroLtIffLe_6 hne0 hB0
  rw [powEqMul_61 hClosedBallMembership] at h3
  have hle : logLeNatAbs (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ≤ logLeNatAbs X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (xLtY hClosedBallMembership h hb0Impl)
  · exact le_of_eq (xEqY_70 hb0Impl hClosedBallMembership h (by rw [subgroupZMod_3, hPrimrecSuccEqHflat]))

theorem mulBoundInProof_398 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem powBoundInProof_1560 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := mulBoundInProof_398 v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem valueEqZero_1375 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem powIdentity_433 {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA detIsHomogeneous dg derivationRatFunc_2 sAImpl sh sg mvPolynomialBound_2 : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (torsionPoints : dg = 8 * A ^ 7 * dA) (hdx : derivationRatFunc_2 = h ^ 8 * dg + g * (8 * h ^ 7 * detIsHomogeneous)) :
    4 * A ^ 8 * ((sAImpl * detIsHomogeneous - sh * dA) / (A * h)) =
      (mvPolynomialBound_2 * detIsHomogeneous - sh * derivationRatFunc_2) / (2 * h ^ 9) -
        (mvPolynomialBound_2 - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (detIsHomogeneous / h) -
        (sg / 2 - 4 * A ^ 7 * sAImpl) * (detIsHomogeneous / h) := by
  subst hdx torsionPoints
  field_simp
  ring

theorem symbolEqPow_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [valueEqZero_1375 v δ hap]
  · unfold symbol
    field_simp

theorem powBoundInProof_1800 {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem symbolLeMax_8 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (h01Impl : v (c 0) = v (c 1))
    (hbe : v (eighthPowerDifference c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (equivPermLam_2 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := charZeroInProof_11 (K := K) (F := F)
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have memComplSingletonIff_2 : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ memComplSingletonIff_2
  have idealInProof_67 : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have hA0Impl : A ≠ 0 := div_ne_zero hc0 hc1
  have listHeightLog : h ≠ 0 := div_ne_zero hc1 hc3
  have algebraMapInProof_153 : v A = 1 := by rw [hA, map_div₀, h01Impl, div_self hv1]
  have hEquivPermEqMapDiv : eighthPowerDifference c = c 1 ^ 8 * g := by
    rw [eighthPowerDifference, hg, hA]
    field_simp
  have hValuationIdentity_4 : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [hEquivPermEqMapDiv, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have valuationAlgebraMap_5 : v (A - 1) < 1 := subLtOne_52 v h2 A (hg ▸ lt_of_le_of_lt hValuationIdentity_4 idealInProof_67)
  have hRA := (hR K F v δ h2 hap).2 A valuationAlgebraMap_5
  rw [← hg] at hRA
  have hu := powBoundInProof_1800 v A (hg ▸ h4 ▸ hValuationIdentity_4)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, algebraMapInProof_153, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have hExpIdentity_9 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le hExpIdentity_9 (max_le h42 (hValuationIdentity_4.trans h42)))))
  have hx : eighthPowerDifference c / c 3 ^ 8 = h ^ 8 * g := by
    rw [hEquivPermEqMapDiv, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, coordinateWronskian, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have symbolInProof_6 : equivPermLam_2 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [equivPermLam_2, hx, ← hh, hEquivPermEqMapDiv]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (equivPermLam_2 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, symbolInProof_6,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have torsionPoints : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have hidImpl := powIdentity_433 ofMulPow_2 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) hA0Impl listHeightLog torsionPoints hdx
  rw [← hla, ← symbolEqPow_4 D v δ hap ofMulPow_2 g h listHeightLog] at hidImpl
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := powBoundInProof_1560 v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero ofMulPow_2 (pow_ne_zero 8 listHeightLog))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (mulBoundInProof_398 v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (hValuationIdentity_4.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have h8Impl : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, algebraMapInProof_153, one_pow, mul_one]
  rw [h8Impl, hsym, hidImpl, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem addEqMkSingle {F : Type} [Field F]
    (c0 c1 c3Impl g h mkSingle_4 mkSingle_3 mkSingle_2 Dg mkSingle d0 d1 d3 dg detIsHomogeneous : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : c3Impl ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * c3Impl)
    (hCastSuccIdentity : mkSingle_4 = g * mkSingle_3 + c1 * Dg) (isHomogeneousTotalDegree_4 : mkSingle_3 = h * mkSingle_2 + c3Impl * mkSingle) :
    4 * (c0 * (mkSingle_3 * d3 - d1 * mkSingle_2) - mkSingle_4 * (c1 * d3 - d1 * c3Impl) + d0 * (c1 * mkSingle_2 - mkSingle_3 * c3Impl)) =
      -(c0 * c1 * c3Impl) * (4 * ((dg * mkSingle - detIsHomogeneous * Dg) / (g * h)))
        - 4 * c1 * c3Impl * (d0 - g * d1 - c1 * dg) * ((c3Impl * mkSingle_3 - c1 * mkSingle_2) / (c1 * c3Impl))
        - 4 * c3Impl * (d1 - h * d3 - c3Impl * detIsHomogeneous) * (c0 * mkSingle_3 - c1 * mkSingle_4) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst hCastSuccIdentity
  subst isHomogeneousTotalDegree_4
  subst hg
  subst hh
  field_simp
  ring

theorem maxBound_203 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (scaledDifferentialMinor D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (coordinateWronskian D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have hCastSuccIdentity : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have isHomogeneousTotalDegree_4 : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hidImpl : scaledDifferentialMinor D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * coordinateWronskian D c 0 1 / c 1 := by
    have key := addEqMkSingle (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh hCastSuccIdentity isHomogeneousTotalDegree_4
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, coordinateWronskian]
    linear_combination key
  have hE1 : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have hE2Impl : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [hidImpl]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right hE1 _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * coordinateWronskian D c 0 1 / c 1)
          = v (4 * c 3 * coordinateWronskian D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * coordinateWronskian D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * coordinateWronskian D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right hE2Impl _
        _ = v (c 0 * c 1 * c 3 * (8 * (coordinateWronskian D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (coordinateWronskian D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem powIdentity_625 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * scaledDifferentialMinor D δ c 3 = c 3 ^ 7 * scaledDifferentialMinor D δ c 2 - coordinateWronskian D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem powBoundInProof_1814 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (eighthPowerDifference c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (coordinateWronskian D c 0 1) ≤ e * N ^ 2) (residueEqZero_2 : v (equivPermLam_2 D δ c) ≤ v 2 * e ^ 2) :
    v (scaledDifferentialMinor D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have hAlgebraMapNeZero : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := symbolLeMax_8 hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) hAlgebraMapNeZero
  have hIntegrableGtMul := maxBound_203 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at hIntegrableGtMul
  have extInProof_11 : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (equivPermLam_2 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos extInProof_11 he)]
    calc v (equivPermLam_2 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' residueEqZero_2 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have h8Impl : v (8 : F) ≤ v 2 := by
    have e8 : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using oneBound_314 v 4
    rw [e8, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (coordinateWronskian D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have t3Impl : v 8 * max e (v (coordinateWronskian D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' h8Impl (max_le le_rfl t2)
  calc v (scaledDifferentialMinor D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (coordinateWronskian D c 0 1) / (N * N))) := hIntegrableGtMul
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS t3Impl)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem univIdentity_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) :
    v (coordinateWronskian D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (coordinateWronskian D c 1 3)) (max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3))) = B :=
    ⟨_, rfl⟩
  have hLeMaxLeftIdentity_39 : v (coordinateWronskian D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have hLeTransIdentity_44 : v (coordinateWronskian D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hLeTransIdentity_57 : v (coordinateWronskian D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (coordinateWronskian D c j i) = v (coordinateWronskian D c i j) := by
    intro i j
    have e : coordinateWronskian D c j i = -coordinateWronskian D c i j := by simp only [coordinateWronskian]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (coordinateWronskian D c i i) ≤ B := fun i => by
    have e : coordinateWronskian D c i i = 0 := by simp only [coordinateWronskian]; ring
    rw [e, map_zero]
    exact zero_le'
  have hMulEqAdd_16 : c 1 * coordinateWronskian D c 0 3 = c 0 * coordinateWronskian D c 1 3 + c 3 * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
  have genMulMembership : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
  have hMulIdentity_358 : c 3 * coordinateWronskian D c 0 2 = c 2 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
  have hMaxEqMapAdd_2 : v (coordinateWronskian D c 0 3) ≤ B := by
    apply cancel
    calc N * v (coordinateWronskian D c 0 3) = v (c 1 * coordinateWronskian D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * coordinateWronskian D c 1 3 + c 3 * coordinateWronskian D c 0 1) := by rw [hMulEqAdd_16]
      _ ≤ max (v (c 0 * coordinateWronskian D c 1 3)) (v (c 3 * coordinateWronskian D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl hLeMaxLeftIdentity_39)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl hLeTransIdentity_44)
  have valueEqZero_94 : v (coordinateWronskian D c 1 2) ≤ B := by
    apply cancel
    calc N * v (coordinateWronskian D c 1 2) = v (c 3 * coordinateWronskian D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3) := by rw [genMulMembership]
      _ ≤ max (v (c 2 * coordinateWronskian D c 1 3)) (v (c 1 * coordinateWronskian D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl hLeMaxLeftIdentity_39)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl hLeTransIdentity_57)
  have hMaxEqMapAdd : v (coordinateWronskian D c 0 2) ≤ B := by
    apply cancel
    calc N * v (coordinateWronskian D c 0 2) = v (c 3 * coordinateWronskian D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 2 3) := by rw [hMulIdentity_358]
      _ ≤ max (v (c 2 * coordinateWronskian D c 0 3)) (v (c 0 * coordinateWronskian D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl hMaxEqMapAdd_2)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl hLeTransIdentity_57)
  have hallImpl : ∀ i j, v (coordinateWronskian D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact hLeTransIdentity_44 | exact hLeTransIdentity_57 | exact hLeMaxLeftIdentity_39 | exact hMaxEqMapAdd_2 | exact valueEqZero_94 | exact hMaxEqMapAdd
      | (rw [hanti]; first
          | exact hLeTransIdentity_44 | exact hLeTransIdentity_57 | exact hLeMaxLeftIdentity_39 | exact hMaxEqMapAdd_2 | exact valueEqZero_94 | exact hMaxEqMapAdd)
  have extInProof_2 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => hallImpl q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at extInProof_2
  exact lt_irrefl _ (lt_of_le_of_lt extInProof_2 (max_lt h hlt))

theorem mulBoundInProof_289 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio v c = 1)
    (symbolInProof_4 : firstPairValuationRatio v (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio v c < 1) (hnn : pairedWronskianRatio D v c < maxWronskianRatio D v c)
    (algebraMapInProof_156 : maxNonnegative_3 D v δ c ≤ (v 2 * maxWronskianRatio D v c ^ 2) ^ 2)
    (maxNonnegative_10 : maxNonnegative_3 D v δ (existsFrameFlat c) ≤ (v 2 * maxWronskianRatio D v c ^ 2) ^ 2) :
    scaledMinorValuationRatio D v δ c 0 ≤ v 2 * maxWronskianRatio D v c ∧ scaledMinorValuationRatio D v δ c 2 ≤ v 2 * maxWronskianRatio D v c := by
  have hn : ∀ a : Fin 4 → F,
      maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => univEqMax_6
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have inlInr : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm inlInr)
  have hEmNeZero := hem
  rw [firstPairValuationRatio, hN] at hEmNeZero
  have hUnfoldIdentity_7 := symbolInProof_4
  rw [firstPairValuationRatio, epsEq_3, hN] at hUnfoldIdentity_7
  have e0 : existsFrameFlat c 0 = c 2 := rfl
  have e1 : existsFrameFlat c 1 = c 3 := rfl
  rw [e0, e1] at hUnfoldIdentity_7
  have hNbNonneg := hnb
  rw [eighthPowerGapRatio, hN] at hNbNonneg
  have hMaxEqDivLtOne : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq inlInr).mp hEmNeZero
  have hMaxEqDivEqOneIffEq : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq inlInr).mp hUnfoldIdentity_7
  have hEquivPermEqDivLtOne : v (eighthPowerDifference c) < N ^ 8 := (div_lt_one₀ (pow_pos hNLeP 8)).mp hNbNonneg
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hLtOfLeOfLtIdentity_2, hLogEqBy_13, -⟩ := subIdentity_338 v h2 (c 0) (c 1) N hc1 hMaxEqDivLtOne hEquivPermEqDivLtOne
  obtain ⟨coreInProof_93, hPowEqExp, -⟩ := subIdentity_338 v h2 (c 2) (c 3) N hc3 hMaxEqDivEqOneIffEq (by rw [hSubEqMvPolynomial]; exact hEquivPermEqDivLtOne)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : maxWronskianRatio D v c = M / N ^ 2 := by rw [maxWronskianRatio, hN, hM]
  have hsup : ∀ i j, v (coordinateWronskian D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hMaxEqBy_20 : max (v (coordinateWronskian D c 0 1)) (v (coordinateWronskian D c 2 3)) < M := by
    have h := hnn
    rw [pairedWronskianRatio, hep, hN, div_lt_div_iff₀ (pow_pos hNLeP 2) (pow_pos hNLeP 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have hM0Impl : 0 < M := lt_of_le_of_lt zero_le' hMaxEqBy_20
  have hE : 0 < maxWronskianRatio D v c := by rw [hep]; exact div_pos hM0Impl (pow_pos hNLeP 2)
  have hMatrixDistinct : M = maxWronskianRatio D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 inlInr)).mp hep.symm
  have hPowBound_90 : v (coordinateWronskian D c 1 3) = M := by
    rw [← hM]
    exact univIdentity_76 D v c N hNLeP hLtOfLeOfLtIdentity_2 hLogEqBy_13 coreInProof_93 hPowEqExp (hM ▸ hMaxEqBy_20)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : weightedWronskianRatio D v c ≤ maxNonnegative_3 D v δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [weightedWronskianRatio, hem, one_pow, one_mul, mul_one] at hpos
  have hByIdentity_403 : eighthPowerGapRatio v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have hb0Impl : 0 < eighthPowerGapRatio v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ hb0Impl] at hpos
    have : maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 < maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 := by
      calc maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 ≤ maxNonnegative_3 D v δ c * eighthPowerGapRatio v c := hpos
        _ ≤ (v 2 * maxWronskianRatio D v c ^ 2) ^ 2 * eighthPowerGapRatio v c := mul_le_mul' algebraMapInProof_156 le_rfl
        _ = v 4 * maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c := by rw [mul_pow, h4, ← pow_mul]
        _ < eighthPowerGapRatio v c * maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c := by
            refine mul_lt_mul_of_pos_right ?_ hb0Impl
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = maxWronskianRatio D v c ^ 4 * eighthPowerGapRatio v c ^ 2 := by rw [mul_comm (eighthPowerGapRatio v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have hPowEqPowMul_10 : v (eighthPowerDifference c) ≤ v 4 * N ^ 8 := by
    have h := hByIdentity_403
    rw [eighthPowerGapRatio, hN, div_le_iff₀ (pow_pos hNLeP 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have residueEqZero_2 : v (equivPermLam_2 D δ c) ≤ v 2 * maxWronskianRatio D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ algebraMapInProof_156
    unfold maxNonnegative_3
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by rw [← hSubEqMvPolynomial]; rfl
  have hDepEqMulLeMul : eighthPowerGapRatio v (existsFrameFlat c) = eighthPowerGapRatio v c := by rw [eighthPowerGapRatio, eighthPowerGapRatio, hEquivPermIdentity_4, epsEq_3]
  have hPowEqBy_588 : v (equivPermLam_2 D δ (existsFrameFlat c)) ≤ v 2 * maxWronskianRatio D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ maxNonnegative_10
    unfold maxNonnegative_3
    rw [if_pos (by rw [symbolInProof_4, one_pow, hDepEqMulLeMul]; exact hnb)]
    exact le_max_right _ _
  have hlam : v (lam D c) = maxWronskianRatio D v c := by
    have e : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, hLogEqBy_13, hPowEqExp, hPowBound_90, hep,
      pow_two]
  have hLamLeA : v (lam D (existsFrameFlat c)) = maxWronskianRatio D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (coordinateWronskian D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [hPowEqExp, hLogEqBy_13, hPowBound_90, hep, pow_two]
  have hCNotMemAdjoin : ∀ i, existsFrameFlat c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : scaledDifferentialMinor D δ (existsFrameFlat c) 2 = scaledDifferentialMinor D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : existsFrameFlat c 0 = c 2 := rfl
    have a1 : existsFrameFlat c 1 = c 3 := rfl
    have a3 : existsFrameFlat c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have prodEqMul := powBoundInProof_1814 hR K F D v δ h2 hap c hc.ne N (maxWronskianRatio D v c) hLtOfLeOfLtIdentity_2 hLogEqBy_13 hPowEqExp hNLeP hPowEqPowMul_10
    hlam hE (le_trans (le_max_left _ _) (le_of_lt (hMatrixDistinct ▸ hMaxEqBy_20))) residueEqZero_2
  have m0 := powBoundInProof_1814 hR K F D v δ h2 hap (existsFrameFlat c) hCNotMemAdjoin N (maxWronskianRatio D v c) coreInProof_93 hPowEqExp hLogEqBy_13 hNLeP
    (by rw [hEquivPermIdentity_4]; exact hPowEqPowMul_10) hLamLeA hE
    (le_trans (le_max_right _ _) (le_of_lt (hMatrixDistinct ▸ hMaxEqBy_20))) hPowEqBy_588
  rw [hmi] at m0
  constructor
  · rw [scaledMinorValuationRatio, hN, div_le_iff₀ (pow_pos hNLeP 3)]
    exact m0
  · rw [scaledMinorValuationRatio, hN, div_le_iff₀ (pow_pos hNLeP 3)]
    exact prodEqMul

theorem xLeY_21 {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem xLeY_30 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem mulBoundInProof_506 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem xLeY_19 {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem powBoundInProof_1423 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio v c < 1)
    (hpn : firstWronskianRatio D v c < firstPairValuationRatio v c * maxWronskianRatio D v c)
    (algebraMapInProof_156 : maxNonnegative_3 D v δ c ≤ (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) ^ 2)
    (hbig : v 4 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2 < pairedWronskianRatio D v c * maxWronskianRatio D v c)
    (h13 : v (coordinateWronskian D c 1 3) = maxWronskianRatio D v c * maxCoordinateValuation v c ^ 2) :
    eighthPowerGapRatio v c ≤ v 4 * firstPairValuationRatio v c ^ 8 ∧ v (coordinateWronskian D c 2 3) < v (coordinateWronskian D c 0 1) ∧
      scaledMinorValuationRatio D v δ c 2 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ∧
      scaledMinorValuationRatio D v δ c 3 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) := by
  have := charZeroInProof_11 (K := K) (F := F)
  have hn : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  have hExpIdentity_7 : weightedWronskianRatio D v c ≤ maxNonnegative_3 D v δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hMaxNonnegativeEqBy_5 : eighthPowerGapRatio v c < firstPairValuationRatio v c ^ 8 → v (equivPermLam_2 D δ c) ^ 2 ≤ maxNonnegative_3 D v δ c := by
    intro h; unfold maxNonnegative_3; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, firstPairValuationRatio v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxWronskianRatio D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (coordinateWronskian D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (coordinateWronskian D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have hCeilLeIdentity : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have hNLeP : 0 < N := lt_of_lt_of_le hmp hCeilLeIdentity
  have hmN : m < N := by
    rw [firstPairValuationRatio, hm, hN] at hem; exact (div_lt_one₀ hNLeP).mp hem
  have hmeq : m = e * N := by rw [← he, firstPairValuationRatio, hm, hN, div_mul_cancel₀ _ (ne_of_gt hNLeP)]
  have hep : 0 < e := by rw [← he, firstPairValuationRatio, hm, hN]; exact div_pos hmp hNLeP
  have hv2Impl : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have h8Impl : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have hExpEqGcongr : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 hv2Impl
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))
  have hb0Impl : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 2 3 (by decide))
  have hValuation_2 : v (coordinateWronskian D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have hMaxEqBy : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.atTopAlgebraMap 1 3 (by decide))
    rw [hValuation_2] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn algebraMapInProof_156 hbig
  rw [he] at hMaxNonnegativeEqBy_5
  rw [he, hE]
  have hB1 : eighthPowerGapRatio v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hAlgebraMapNeMapNeZero : 0 < eighthPowerGapRatio v c := lt_of_le_of_lt zero_le' hlt
    have h := hExpIdentity_7.trans algebraMapInProof_156
    rw [weightedWronskianRatio, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) hAlgebraMapNeMapNeZero)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * eighthPowerGapRatio v c) =
        E ^ 4 * eighthPowerGapRatio v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * eighthPowerGapRatio v c * eighthPowerGapRatio v c ≤ E ^ 4 * eighthPowerGapRatio v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * eighthPowerGapRatio v c * eighthPowerGapRatio v c = E ^ 4 * eighthPowerGapRatio v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos hMaxEqBy 4) hAlgebraMapNeMapNeZero)))

  have hPowIdentity_173 : eighthPowerGapRatio v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right hExpEqGcongr (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (eighthPowerDifference c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [eighthPowerGapRatio, hN, div_le_iff₀ (pow_pos hNLeP 8)] at h
    rw [hmeq, mul_pow, ← mul_assoc]; exact h
  have hEquivPermEqDivLtOne : v (eighthPowerDifference c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right hExpEqGcongr (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hPowerSeriesIdentity_8, hMeasurableConstIdentity, -⟩ := subIdentity_338 v h2 (c 0) (c 1) m hc1 hm hEquivPermEqDivLtOne
  have hMaxIdentity_63 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨coreInProof_93, hPowEqExp, -⟩ := subIdentity_338 v h2 (c 2) (c 3) N hc3 hMaxIdentity_63 (by
    rw [hSubEqMvPolynomial]; exact hEquivPermEqDivLtOne.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have hCardEqBy_7 : v 4 * m ^ 2 * E < max a b := by
    rw [pairedWronskianRatio, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hNLeP 2)] at hbig
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [hmeq]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at hbig
    exact lt_of_mul_lt_mul_right hbig zero_le'
  have hsum : c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3 =
      c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 := by
    linear_combination powEqEquivPerm_9 D c hc.eq
  have hvalImpl : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (eighthPowerDifference c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, coreInProof_93, hMeasurableConstIdentity, hPowerSeriesIdentity_8, hPowEqExp, hValuation_2, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at hCardEqBy_7
    rcases le_max_iff.mp hvalImpl with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp hNLeP) hb0Impl)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (eighthPowerDifference c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right hCardEqBy_7
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos hNLeP 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have hL0Impl : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (coordinateWronskian D c 3 1) = E * N ^ 2 := by
    have e : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
    rw [e, Valuation.map_neg, hValuation_2]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr hL0Impl
  have hLLeM : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, hMeasurableConstIdentity, hPowEqExp,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt hNLeP))]
    apply mul_right_cancel₀ (ne_of_gt hNLeP)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have symbolInProof_6 : v (equivPermLam_2 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    xLeY_30 ((hMaxNonnegativeEqBy_5 hPowIdentity_173).trans algebraMapInProof_156)
  have hPowIdentity_703 : v (equivPermLam_2 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (equivPermLam_2 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' symbolInProof_6 le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [hmeq]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := symbolLeMax_8 hR K F D v δ h2 hap c hc.ne (hPowerSeriesIdentity_8.trans hMeasurableConstIdentity.symm)
    (by rw [hMeasurableConstIdentity]; exact hbe) hL0Impl
  obtain ⟨mvPolynomialInProof_18, mvPolynomialInProof_11⟩ : ∃ mvPolynomialInProof_18, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = mvPolynomialInProof_18 := ⟨_, rfl⟩
  rw [hPowEqExp, hMeasurableConstIdentity, hL, mvPolynomialInProof_11] at hB
  have hmSImpl : m * mvPolynomialInProof_18 ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * mvPolynomialInProof_18 * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * mvPolynomialInProof_18 * (m ^ 4 * L)
            ≤ m * (v (equivPermLam_2 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (equivPermLam_2 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (equivPermLam_2 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl hPowIdentity_703
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← hLLeM, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact xLeY_19 (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * mvPolynomialInProof_18 ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [hLLeM, mul_assoc]
  have hpa : a < m * E * N := by
    rw [firstWronskianRatio, hN, ha, div_lt_iff₀ (pow_pos hNLeP 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [hmeq, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := maxBound_203 D v δ hap c hc.ne
  rw [hPowerSeriesIdentity_8, hMeasurableConstIdentity, hPowEqExp, mvPolynomialInProof_11, hL, ha] at hC
  have hLeTransIdentity_97 : v 8 ≤ v 2 := by
    rw [h8Impl, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact hExpEqGcongr.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max mvPolynomialInProof_18 (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice mvPolynomialInProof_18 (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact hmSImpl
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' hLeTransIdentity_97 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [hLLeM, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hLeTransIdentity_97 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact xLeY_19 hmp h''
  have hT2Impl : v (scaledDifferentialMinor D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (scaledDifferentialMinor D δ c 2) ≤ m * m * N * max mvPolynomialInProof_18 (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max mvPolynomialInProof_18 (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos hNLeP 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [hmeq, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have hDe := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hDe
    have hPowEqOnePow : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hPowEqOnePow
    norm_num at hDe
    linear_combination hDe
  have hidImpl := powIdentity_625 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at hidImpl
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have hPowLeX_3 : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply mulBoundInProof_506 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, hMeasurableConstIdentity]; exact pow_le_pow_left₀ zero_le' hCeilLeIdentity 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = eighthPowerDifference c := by
        simp only [eighthPowerDifference]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' hCeilLeIdentity 8))
  have hy4Impl : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply mulBoundInProof_506 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, coreInProof_93])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -eighthPowerDifference c := by
        simp only [eighthPowerDifference]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' hCeilLeIdentity 8))
  have hBijectiveKerEqSpanEq : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ hv2Impl]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' hBijectiveKerEqSpanEq 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have comapAlgebraMap_11 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (scaledDifferentialMinor D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * scaledDifferentialMinor D δ c 2) (coordinateWronskian D c 0 1 * Q)
    rw [← hidImpl, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      coreInProof_93, hPowEqExp, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl hT2Impl) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le comapAlgebraMap_11
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have h3Impl : v (scaledDifferentialMinor D δ c 3) ≤ v 2 * m * E * N ^ 2 := xLeY_21 (pow_pos hNLeP 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [scaledMinorValuationRatio, hN]; exact hconv _ hT2Impl
  · rw [scaledMinorValuationRatio, hN]; exact hconv _ h3Impl

theorem powBoundInProof_1526 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 v δ) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio v c < 1)
    (hpn : firstWronskianRatio D v c < firstPairValuationRatio v c * maxWronskianRatio D v c)
    (algebraMapInProof_156 : maxNonnegative_3 D v δ c ≤ (v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2) ^ 2)
    (hbig : v 4 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ^ 2 < pairedWronskianRatio D v c * maxWronskianRatio D v c)
    (h13 : v (coordinateWronskian D c 1 3) = maxWronskianRatio D v c * maxCoordinateValuation v c ^ 2) :
    eighthPowerGapRatio v c ≤ v 4 * firstPairValuationRatio v c ^ 8 ∧ v (coordinateWronskian D c 2 3) < v (coordinateWronskian D c 0 1) ∧
      scaledMinorValuationRatio D v δ c 2 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) ∧ scaledMinorValuationRatio D v δ c 3 ≤ v 2 * (firstPairValuationRatio v c * maxWronskianRatio D v c) :=
  powBoundInProof_1423 hR K F D v δ h2 hap c hc hem hpn algebraMapInProof_156 hbig h13

theorem linearCombinationValuationEq {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem maxBound_183 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem valuationMapEqOfSubLtEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.finsuppStrictBound A < S.finsuppStrictBound M)
    (hB : S.finsuppStrictBound B < S.finsuppStrictBound M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply eqOrNeZeroLtIffLt S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem unfoldMatrixEq_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat c) 2 = scaledDifferentialMinor D δ c 0 := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [existsFrameFlat, Fin.succAbove, Fin.lt_def]
  ring

theorem bBound_53 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (h01Impl : v (coordinateWronskian D c 0 1) ≤ B)
    (hAddSubgroupBound : v (coordinateWronskian D c 0 2) ≤ B) (hAddNeZero_2 : v (coordinateWronskian D c 0 3) ≤ B) (h12 : v (coordinateWronskian D c 1 2) ≤ B)
    (h13 : v (coordinateWronskian D c 1 3) ≤ B) (h23 : v (coordinateWronskian D c 2 3) ≤ B) (i j : Fin 4) :
    v (coordinateWronskian D c i j) ≤ B := by
  have hsym : ∀ i j, v (coordinateWronskian D c i j) ≤ B → v (coordinateWronskian D c j i) ≤ B := fun i j h => by
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (coordinateWronskian D c i i) ≤ B := fun i => by simp [coordinateWronskian]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact h01Impl | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ h01Impl | exact hsym _ _ hAddSubgroupBound | exact hsym _ _ hAddNeZero_2
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem notLeValuationLe {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem powStrictBound_115 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (hbig : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right hbig (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powStrictBound_145 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (hbig : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right hbig (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powStrictBound_69 {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem nonnegativeLeUnivSup {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c = 1) (symbolInProof_4 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio S.finsuppStrictBound c < 1)
    (hnn : pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c) (hlt : eighthPowerGapRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c < pairedWronskianRatio D S.finsuppStrictBound c)
    (hmi : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0 ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ∧ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c)
    (hbig : S.finsuppStrictBound 4 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) (d : S.Dir) :
    pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => univEqMax_6
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc2Impl : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (coordinateWronskian D c j i) = v (coordinateWronskian D c i j) := by
    intro v i j
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  have inlInr : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm inlInr)
  have hMaxEqDivLtOne : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = N := by
    have h := hem
    rw [firstPairValuationRatio, hN] at h
    exact (div_eq_one_iff_eq inlInr).mp h
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = N := by
    have h := symbolInProof_4
    rw [firstPairValuationRatio, epsEq_3, hN] at h
    exact (div_eq_one_iff_eq inlInr).mp h
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := by
    have h := hnb
    rw [eighthPowerGapRatio, hN] at h
    exact (div_lt_one₀ (pow_pos hNLeP 8)).mp h
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hLtOfLeOfLtIdentity_2, hLogEqBy_13, hLtOfLtOfLeIdentity_7⟩ := subIdentity_338 S.finsuppStrictBound S.small (c 0) (c 1) N hc1 hMaxEqDivLtOne hbe
  obtain ⟨coreInProof_93, hPowEqExp, hValuationSubringEqMul_2⟩ :=
    subIdentity_338 S.finsuppStrictBound S.small (c 2) (c 3) N hc3 hMaxEqDivEqOneIffEq (by rw [hSubEqMvPolynomial]; exact hbe)
  have hPowBound_94 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1) := (Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hsup : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, hMEqAdd⟩ : ∃ m, max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = m := ⟨_, rfl⟩
  have hArithmeticEqLeMaxLeft : S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ m := hMEqAdd ▸ le_max_left _ _
  have hLeMaxRightIdentity_25 : S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ m := hMEqAdd ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le hPowBound_94 hArithmeticEqLeMaxLeft
  have hkeyImpl : S.finsuppStrictBound (eighthPowerDifference c) * S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [eighthPowerGapRatio, maxWronskianRatio, pairedWronskianRatio, hN, hr, hMEqAdd, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos hNLeP 8)
      (pow_pos hNLeP 2)) (pow_pos hNLeP 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.finsuppStrictBound (eighthPowerDifference c * coordinateWronskian D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hkeyImpl
  have t2 := powStrictBound_157 S.finsuppStrictBound (c 1) (c 3) (c 2) (coordinateWronskian D c 2 3) N m hLogEqBy_13 hPowEqExp hc3 hLeMaxRightIdentity_25 hm hNLeP hValuationSubringEqMul_2
  have t3Impl := powStrictBound_157 S.finsuppStrictBound (c 3) (c 1) (c 0) (coordinateWronskian D c 0 1) N m hPowEqExp hLogEqBy_13 hc1 hArithmeticEqLeMaxLeft hm hNLeP hLtOfLtOfLeIdentity_7
  have hidImpl : c 1 * c 3 * (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) =
      eighthPowerDifference c * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * coordinateWronskian D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination powEqEquivPerm_9 D c hc.eq
  have hdiff : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3 - c 1 ^ 6 * coordinateWronskian D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.finsuppStrictBound (Valuation.map_sub_lt S.finsuppStrictBound t1 t2) t3Impl
    rw [← hidImpl, Valuation.map_mul, Valuation.map_mul, hLogEqBy_13, hPowEqExp] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have hvImpl : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m ∧ S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by
    rcases lt_trichotomy (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) with h | h | h
    · exfalso
      have hMaxEqRightIdentity : S.finsuppStrictBound (coordinateWronskian D c 2 3) = m := by rw [← hMEqAdd, max_eq_right h.le]
      have hlt2 : S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) < S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt2, Valuation.map_mul, map_pow, hPowEqExp, hMaxEqRightIdentity,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have hmxImpl : max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) = S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← hMEqAdd, hmxImpl], by rw [← h, ← hMEqAdd, hmxImpl]⟩
    · exfalso
      have hMaxEqLeftIdentity_3 : S.finsuppStrictBound (coordinateWronskian D c 0 1) = m := by rw [← hMEqAdd, max_eq_left h.le]
      have hlt2 : S.finsuppStrictBound (c 3 ^ 6 * coordinateWronskian D c 2 3) < S.finsuppStrictBound (c 1 ^ 6 * coordinateWronskian D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hLogEqBy_13, hPowEqExp]
        exact mul_lt_mul_of_pos_left h (pow_pos hNLeP 6)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt2, Valuation.map_mul, map_pow, hLogEqBy_13, hMaxEqLeftIdentity_3,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) = maxWronskianRatio D S.finsuppStrictBound c * N ^ 2 := by
    rw [maxWronskianRatio, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hNonnegativeEqLeMaxRight_3 : m = pairedWronskianRatio D S.finsuppStrictBound c * N ^ 2 := by
    rw [pairedWronskianRatio, hN, hMEqAdd, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hEquivPermEqPow_8 : S.finsuppStrictBound (eighthPowerDifference c) = eighthPowerGapRatio S.finsuppStrictBound c * N ^ 8 := by
    rw [eighthPowerGapRatio, hN, div_mul_cancel₀ _ (pow_ne_zero 8 inlInr)]
  have hMStrictBound_2 : m < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := by
    rw [hNonnegativeEqLeMaxRight_3, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos hNLeP 2)
  have hE0 : 0 < maxWronskianRatio D S.finsuppStrictBound c := lt_of_le_of_lt zero_le' hnn
  have R1Impl : c 1 * coordinateWronskian D c 0 3 = c 0 * coordinateWronskian D c 1 3 + c 3 * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
  have R2Impl : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 + c 1 * coordinateWronskian D c 3 2 := by simp only [coordinateWronskian]; ring
  have SubmoduleEvalCondition : c 1 * coordinateWronskian D c 0 2 = c 0 * coordinateWronskian D c 1 2 + c 2 * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
  have valuationEqExp_2 : c 0 * coordinateWronskian D c 1 3 = c 1 * coordinateWronskian D c 0 3 + c 3 * coordinateWronskian D c 1 0 := by simp only [coordinateWronskian]; ring
  have IsAlgClosedDualNumberCondition : c 2 * coordinateWronskian D c 1 3 = c 3 * coordinateWronskian D c 1 2 + c 1 * coordinateWronskian D c 2 3 := by simp only [coordinateWronskian]; ring
  have SubringIooCarrierCondition : c 0 * coordinateWronskian D c 1 2 = c 1 * coordinateWronskian D c 0 2 + c 2 * coordinateWronskian D c 1 0 := by simp only [coordinateWronskian]; ring
  have hMaxEqMapAdd_2 : S.finsuppStrictBound (coordinateWronskian D c 0 3) ≤ max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m := by
    refine le_trans (maxBound_183 S.finsuppStrictBound R1Impl hLogEqBy_13 hLtOfLeOfLtIdentity_2 hPowEqExp hNLeP) ?_
    exact max_le_max le_rfl hArithmeticEqLeMaxLeft
  have valueEqZero_94 : S.finsuppStrictBound (coordinateWronskian D c 1 2) ≤ max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m := by
    refine le_trans (maxBound_183 S.finsuppStrictBound R2Impl hPowEqExp coreInProof_93 hLogEqBy_13 hNLeP) ?_
    rw [hneg S.finsuppStrictBound 2 3]
    exact max_le_max le_rfl hLeMaxRightIdentity_25
  have hMaxEqMapAdd : S.finsuppStrictBound (coordinateWronskian D c 0 2) ≤ max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m := by
    refine le_trans (maxBound_183 S.finsuppStrictBound SubmoduleEvalCondition hLogEqBy_13 hLtOfLeOfLtIdentity_2 coreInProof_93 hNLeP) ?_
    exact max_le valueEqZero_94 (le_trans hArithmeticEqLeMaxLeft (le_max_right _ _))
  have hallImpl := bBound_53 D S.finsuppStrictBound c (max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) m)
    (le_trans hArithmeticEqLeMaxLeft (le_max_right _ _)) hMaxEqMapAdd hMaxEqMapAdd_2 valueEqZero_94 (le_max_left _ _)
    (le_trans hLeMaxRightIdentity_25 (le_max_right _ _))
  have hPowBound_103 : S.finsuppStrictBound (coordinateWronskian D c 1 3) = maxWronskianRatio D S.finsuppStrictBound c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (hallImpl r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hMStrictBound_2) (lt_irrefl _)
  rw [hep] at hMStrictBound_2
  have hlt2 : S.finsuppStrictBound (c 1 * coordinateWronskian D c 2 3) < S.finsuppStrictBound (c 2 * coordinateWronskian D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, hLogEqBy_13, coreInProof_93, hvImpl.2, hPowBound_103]
    exact mul_lt_mul_of_pos_left hMStrictBound_2 hNLeP
  have hPowBound_125 : S.finsuppStrictBound (coordinateWronskian D c 1 2) = maxWronskianRatio D S.finsuppStrictBound c * N ^ 2 :=
    (linearCombinationValuationEq S.finsuppStrictBound IsAlgClosedDualNumberCondition hlt2 (coreInProof_93.trans hPowEqExp.symm) hc2Impl).trans hPowBound_103
  have symbolInProof_5 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc1 hLtOfLtOfLeIdentity_7) d)
  have symbolInProof_8 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (subStrictBound_13 S.finsuppStrictBound _ _ hc3 hValuationSubringEqMul_2) d)
  have hlt1 : S.finsuppStrictBound (c 3 * coordinateWronskian D c 1 0) < S.finsuppStrictBound (c 0 * coordinateWronskian D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, hPowEqExp, hLtOfLeOfLtIdentity_2, hneg S.finsuppStrictBound 0 1, hvImpl.1, hPowBound_103]
    exact mul_lt_mul_of_pos_left hMStrictBound_2 hNLeP
  have hLtOfLeOfNeIdentity_2 : S.finsuppStrictBound (c 2 * coordinateWronskian D c 1 0) < S.finsuppStrictBound (c 0 * coordinateWronskian D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, coreInProof_93, hLtOfLeOfLtIdentity_2, hneg S.finsuppStrictBound 0 1, hvImpl.1, hPowBound_125]
    exact mul_lt_mul_of_pos_left hMStrictBound_2 hNLeP
  have hEps_12 : S.w d (coordinateWronskian D c 0 3) = S.w d (coordinateWronskian D c 1 3) :=
    linearCombinationValuationEq (S.w d) valuationEqExp_2 (eqOrNeZeroLtIffLt S hlt1 d) symbolInProof_5 hc0
  have hPowEqDivLeDivOfNonnegLeft : S.w d (coordinateWronskian D c 1 2) = S.w d (coordinateWronskian D c 1 3) :=
    linearCombinationValuationEq (S.w d) IsAlgClosedDualNumberCondition (eqOrNeZeroLtIffLt S hlt2 d) symbolInProof_8 hc2Impl
  have hPairIdentityDistinct : S.w d (coordinateWronskian D c 0 2) = S.w d (coordinateWronskian D c 1 2) :=
    linearCombinationValuationEq (S.w d) SubringIooCarrierCondition (eqOrNeZeroLtIffLt S hLtOfLeOfNeIdentity_2 d) symbolInProof_5 hc0
  have hSymbol_12 : S.w d (coordinateWronskian D c 0 1) < S.w d (coordinateWronskian D c 1 3) :=
    eqOrNeZeroLtIffLt S (by rw [hvImpl.1, hPowBound_103]; exact hMStrictBound_2) d
  have hEps_14 : S.w d (coordinateWronskian D c 2 3) < S.w d (coordinateWronskian D c 1 3) :=
    eqOrNeZeroLtIffLt S (by rw [hvImpl.2, hPowBound_103]; exact hMStrictBound_2) d
  have hUnivIdentity_33 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2)) =
      S.w d (coordinateWronskian D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact bBound_53 D (S.w d) c _ hSymbol_12.le (hPairIdentityDistinct.trans hPowEqDivLeDivOfNonnegLeft).le hEps_12.le hPowEqDivLeDivOfNonnegLeft.le le_rfl
      hEps_14.le q.1 q.2
  have hProdNeZeroIffDistinct : 0 < maxCoordinateValuation (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hSymbol : maxWronskianRatio D (S.w d) c * maxCoordinateValuation (S.w d) c ^ 2 = S.w d (coordinateWronskian D c 1 3) := by
    rw [maxWronskianRatio, hUnivIdentity_33, div_mul_cancel₀ _ (pow_ne_zero 2 hProdNeZeroIffDistinct.ne')]
  have hSymbol_6 : pairedWronskianRatio D (S.w d) c * maxCoordinateValuation (S.w d) c ^ 2 =
      max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) := by
    rw [pairedWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hProdNeZeroIffDistinct.ne')]
  have detFinThree_13 : S.w d (c 3 ^ 6 * coordinateWronskian D c 2 3) = S.w d (c 1 ^ 6 * coordinateWronskian D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S (by
      rw [Valuation.map_mul, map_pow, hLogEqBy_13, hvImpl.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hLeTransIdentity_84 : S.finsuppStrictBound 4 ≤ 1 := by simpa using oneBound_314 S.finsuppStrictBound 4
  have h8Impl : S.finsuppStrictBound 8 ≤ S.finsuppStrictBound 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 4 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right hLeTransIdentity_84 _
      _ = S.finsuppStrictBound 2 := mul_one _
  have hmuImpl : ∀ k, scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c →
      S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c k) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c * N ^ 3 := by
    intro k hk
    rw [scaledMinorValuationRatio, hN, div_le_iff₀ (pow_pos hNLeP 3)] at hk
    have hB := subLePow_5 D S.finsuppStrictBound S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : scaledDifferentialMinor D (S.δ d) c k = scaledDifferentialMinor D S.δ0 c k + (scaledDifferentialMinor D (S.δ d) c k - scaledDifferentialMinor D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.finsuppStrictBound 8 * (maxWronskianRatio D S.finsuppStrictBound c * N ^ 3) := hB
      _ ≤ S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound c * N ^ 3) := mul_le_mul_left h8Impl _
      _ = S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c * N ^ 3 := (mul_assoc _ _ _).symm
  have hMuNeZero := hmuImpl 0 hmi.1
  have hmu2 := hmuImpl 2 hmi.2
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hCardEqBy_7 : S.finsuppStrictBound 2 ^ 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    rw [← h4]; exact hbig
  have hlast : S.finsuppStrictBound (coordinateWronskian D c 1 3) * (S.finsuppStrictBound (eighthPowerDifference c) * N * S.finsuppStrictBound (coordinateWronskian D c 1 3)) <
      S.finsuppStrictBound (coordinateWronskian D c 1 3) * (N ^ 8 * N * m) := by
    rw [hPowBound_103, hEquivPermEqPow_8, hNonnegativeEqLeMaxRight_3]
    exact powStrictBound_69 hlt hE0 hNLeP
  obtain ⟨argInProof_2, hNdImpl⟩ : ∃ argInProof_2, maxCoordinateValuation (S.w d) c = argInProof_2 := ⟨_, rfl⟩
  rw [hNdImpl] at hProdNeZeroIffDistinct hSymbol hSymbol_6
  have hLeTransIdentity_33 : ∀ k, derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c) ≤ univSup_4 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have hPowBound_4 : S.w d (c 3) = argInProof_2 := by
      rw [← hNdImpl, hn, symbolInProof_5, symbolInProof_8, max_self, max_self, max_eq_right h.le]
    have hidImpl : equivPerm_8 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * scaledDifferentialMinor D (S.δ d) c 2 ^ 2 +
        coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1) + coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3) := by
      rw [equivPerm_8, div_mul_cancel₀ _ (pow_ne_zero 14 hc2Impl)]; ring
    have hA : S.finsuppStrictBound (c 0 ^ 7 * scaledDifferentialMinor D (S.δ d) c 2 ^ 2) <
        S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hLtOfLeOfLtIdentity_2, coreInProof_93, hPowEqExp, hPowBound_103, hvImpl.1, hNonnegativeEqLeMaxRight_3]
      exact powStrictBound_115 hmu2 hCardEqBy_7 hNLeP
    have hB : S.finsuppStrictBound (coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3)) <
        S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hLtOfLeOfLtIdentity_2, coreInProof_93, hPowEqExp, hvImpl.1]
      exact hlast
    have hT := valuationMapEqOfSubLtEq S hidImpl hA hB d
    have pairInProof_27 : S.w d (coordinateWronskian D c 2 3) ≤ S.w d (coordinateWronskian D c 0 1) :=
      notLeValuationLe (S.w d) hc3 h.le detFinThree_13.symm
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 c) = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) c) := by
      have hk : equivPermLam 0 c = c := rfl
      have h0Impl : ¬ S.w d (c 0) = maxCoordinateValuation (S.w d) c := by
        rw [hNdImpl, ← hPowBound_4, symbolInProof_5]; exact ne_of_lt h
      have h2' : S.w d (c 2) = maxCoordinateValuation (S.w d) c := by rw [hNdImpl, ← hPowBound_4, symbolInProof_8]
      rw [hk, derivativeInProof_2, if_neg h0Impl, if_pos h2', hNdImpl]
    refine le_trans ?_ (hLeTransIdentity_33 0)
    rw [hnuImpl, ← mul_le_mul_iff_left₀ (pow_pos hProdNeZeroIffDistinct 13)]
    calc pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c * argInProof_2 ^ 13
        = (pairedWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * (maxWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * argInProof_2 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 := by
          rw [hSymbol_6, hSymbol]
      _ ≤ S.w d (coordinateWronskian D c 0 1) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl pairInProof_27) _) _
      _ = S.w d (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_8, hPowBound_4]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (equivPerm_8 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) c) * argInProof_2 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_8, hPowBound_4]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = argInProof_2 := by
      rw [← hNdImpl, hn, symbolInProof_5, symbolInProof_8, max_self, max_self, h, max_self]
    have hidImpl : equivPerm_6 D (S.δ d) c * c 0 ^ 7 = scaledDifferentialMinor D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3 + 0 := by
      rw [equivPerm_6, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 ^ 2) < S.finsuppStrictBound (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hLogEqBy_13, coreInProof_93, hPowBound_103, hvImpl.2, hNonnegativeEqLeMaxRight_3]
      exact powStrictBound_145 hMuNeZero hCardEqBy_7 hNLeP
    have hB : S.finsuppStrictBound (0 : F) < S.finsuppStrictBound (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := valuationMapEqOfSubLtEq S hidImpl hA hB d
    have pairInProof_27 : S.w d (coordinateWronskian D c 0 1) ≤ S.w d (coordinateWronskian D c 2 3) :=
      notLeValuationLe (S.w d) hc1 h.ge detFinThree_13
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 c) = argInProof_2 * S.w d (equivPerm_6 D (S.δ d) c) := by
      have hk : equivPermLam 0 c = c := rfl
      have h0Impl : S.w d (c 0) = maxCoordinateValuation (S.w d) c := by rw [hNdImpl, ← hN1, symbolInProof_5]
      rw [hk, derivativeInProof_2, if_pos h0Impl, hNdImpl]
    refine le_trans ?_ (hLeTransIdentity_33 0)
    rw [hnuImpl, ← mul_le_mul_iff_left₀ (pow_pos hProdNeZeroIffDistinct 6)]
    calc pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c * argInProof_2 ^ 6
        = (pairedWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * (maxWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * argInProof_2 ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 2 := by
          rw [hSymbol_6, hSymbol]
      _ ≤ S.w d (coordinateWronskian D c 2 3) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le pairInProof_27 le_rfl) _) _
      _ = S.w d (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [symbolInProof_8, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (equivPerm_6 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = argInProof_2 * S.w d (equivPerm_6 D (S.δ d) c) * argInProof_2 ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_5, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = argInProof_2 := by
      rw [← hNdImpl, hn, symbolInProof_5, symbolInProof_8, max_self, max_self, max_eq_left h.le]
    have hidImpl : equivPerm_8 D (S.δ d) (existsFrameFlat c) * c 0 ^ 14 = c 2 ^ 7 * scaledDifferentialMinor D (S.δ d) c 0 ^ 2 +
        coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3) + coordinateWronskian D c 3 1 * (eighthPowerDifference c * c 2 * coordinateWronskian D c 3 1) := by
      have e : equivPerm_8 D (S.δ d) (existsFrameFlat c) = (c 2 ^ 7 * scaledDifferentialMinor D (S.δ d) c 0 ^ 2 + coordinateWronskian D c 3 1 *
          (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3 + eighthPowerDifference c * c 2 * coordinateWronskian D c 3 1)) / c 0 ^ 14 := by
        rw [equivPerm_8, unfoldMatrixEq_13, ← hSubEqMvPolynomial]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.finsuppStrictBound (c 2 ^ 7 * scaledDifferentialMinor D (S.δ d) c 0 ^ 2) <
        S.finsuppStrictBound (coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.finsuppStrictBound 1 3, hLtOfLeOfLtIdentity_2, hLogEqBy_13, coreInProof_93, hPowBound_103, hvImpl.2, hNonnegativeEqLeMaxRight_3]
      exact powStrictBound_115 hMuNeZero hCardEqBy_7 hNLeP
    have hB : S.finsuppStrictBound (coordinateWronskian D c 3 1 * (eighthPowerDifference c * c 2 * coordinateWronskian D c 3 1)) <
        S.finsuppStrictBound (coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.finsuppStrictBound 1 3, hLtOfLeOfLtIdentity_2, hLogEqBy_13, coreInProof_93, hvImpl.2]
      exact hlast
    have hT := valuationMapEqOfSubLtEq S hidImpl hA hB d
    have pairInProof_27 : S.w d (coordinateWronskian D c 0 1) ≤ S.w d (coordinateWronskian D c 2 3) :=
      notLeValuationLe (S.w d) hc1 h.le detFinThree_13
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 c) = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) (existsFrameFlat c)) := by
      have hk : equivPermLam 2 c = existsFrameFlat c := rfl
      have h0Impl : ¬ S.w d (existsFrameFlat c 0) = maxCoordinateValuation (S.w d) (existsFrameFlat c) := by
        rw [epsEq_3, hNdImpl, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [symbolInProof_8]; exact ne_of_lt h
      have h2' : S.w d (existsFrameFlat c 2) = maxCoordinateValuation (S.w d) (existsFrameFlat c) := by
        rw [epsEq_3, hNdImpl, ← hN1]
        exact symbolInProof_5
      rw [hk, derivativeInProof_2, if_neg h0Impl, if_pos h2', epsEq_3, hNdImpl]
    refine le_trans ?_ (hLeTransIdentity_33 2)
    rw [hnuImpl, ← mul_le_mul_iff_left₀ (pow_pos hProdNeZeroIffDistinct 13)]
    calc pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c * argInProof_2 ^ 13
        = (pairedWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * (maxWronskianRatio D (S.w d) c * argInProof_2 ^ 2) * argInProof_2 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (coordinateWronskian D c 0 1)) (S.w d (coordinateWronskian D c 2 3)) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 := by
          rw [hSymbol_6, hSymbol]
      _ ≤ S.w d (coordinateWronskian D c 2 3) * S.w d (coordinateWronskian D c 1 3) * argInProof_2 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le pairInProof_27 le_rfl) _) _
      _ = S.w d (coordinateWronskian D c 3 1 * (c 0 ^ 8 * c 1 * coordinateWronskian D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, symbolInProof_5, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (equivPerm_8 D (S.δ d) (existsFrameFlat c) * c 0 ^ 14) := hT.symm
      _ = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) (existsFrameFlat c)) * argInProof_2 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [symbolInProof_5, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mulIdentity_959 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (coordinateWronskian D c 0 3 - coordinateWronskian D c 0 2) = c 0 * coordinateWronskian D c 2 3 - (c 2 - c 3) * coordinateWronskian D c 0 3 ∧
      c 3 * (coordinateWronskian D c 1 2 - coordinateWronskian D c 1 3) = (c 2 - c 3) * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by
  constructor <;> simp only [coordinateWronskian] <;> ring

theorem mulStrictBound_22 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem ltOfLeOfLtZeroLeEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (coordinateWronskian D c i j) ≤ M)
    (h01Impl : v (coordinateWronskian D c 0 1) < M) (hPowBound_93 : v (coordinateWronskian D c 2 3) < M) (i j : Fin 4)
    (hij : v (coordinateWronskian D c i j) = M) : v (coordinateWronskian D c 0 2) = M ∨ v (coordinateWronskian D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' h01Impl
  have hsym : ∀ i j, v (coordinateWronskian D c j i) = v (coordinateWronskian D c i j) := fun i j => by
    rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, coordinateWronskian D c i i = 0 := fun i => by simp only [coordinateWronskian]; ring
  obtain ⟨r1, r2⟩ := mulIdentity_959 D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have hMulIdentity_32 : v (coordinateWronskian D c 0 3 - coordinateWronskian D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h0 hPowBound_93.le hMp)
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h23 (hM 0 3) hMp))
  have e12Impl : v (coordinateWronskian D c 1 2 - coordinateWronskian D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact mulStrictBound_22 h1 hPowBound_93.le hMp))
  have hLinearCombinationIdentity : v (coordinateWronskian D c 0 3) = M → v (coordinateWronskian D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact hMulIdentity_32)
  have hAddCommIdentity : v (coordinateWronskian D c 1 2) = M → v (coordinateWronskian D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact e12Impl)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (hLinearCombinationIdentity hij) | exact Or.inr (hAddCommIdentity hij)
    | exact Or.inl (hLinearCombinationIdentity (by rw [← hsym]; exact hij))
    | exact Or.inr (hAddCommIdentity (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt h01Impl)) | (exfalso; exact absurd hij (ne_of_lt hPowBound_93))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt h01Impl))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt hPowBound_93))

theorem maxLtMul {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (hbig : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ hbig
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem powLtN {t e E n : Γ} (he : e ≤ 1) (hbig : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at hbig
    exact lt_of_mul_lt_mul_right hbig zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem equivPermEqPow_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.finsuppStrictBound (c 0) ≤ e * N) (h2 : S.finsuppStrictBound (c 2) = N)
    (h3 : S.finsuppStrictBound (c 3) = N)
    (hmi : S.finsuppStrictBound (scaledDifferentialMinor D δ c 2) ≤ max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3)
    (hP : S.finsuppStrictBound (coordinateWronskian D c 1 3) = E * N ^ 2) (hQ : S.finsuppStrictBound (coordinateWronskian D c 0 1) = n * N ^ 2)
    (hB : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8)
    (hbig : S.finsuppStrictBound 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (equivPerm_8 D δ c) =
      S.w d (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.finsuppStrictBound 2 ≤ 1 := S.small.le
  have hnum : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1) +
      coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3))) / c 2 ^ 14 := by
    simp only [equivPerm_8]; ring
  have hY : S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have primesInProof_23 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.finsuppStrictBound (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2) <
      S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.finsuppStrictBound (c 0) ^ 7 * S.finsuppStrictBound (scaledDifferentialMinor D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (maxLtMul ht he hbig) (pow_pos hN 13)
  have hZImpl : S.finsuppStrictBound (coordinateWronskian D c 1 3 * (eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3)) <
      S.finsuppStrictBound (coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ primesInProof_23
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.finsuppStrictBound (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.finsuppStrictBound (eighthPowerDifference c) * S.finsuppStrictBound (c 0) * (E * N ^ 2) ≤ S.finsuppStrictBound (eighthPowerDifference c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.finsuppStrictBound 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (powLtN he hbig) (pow_pos hN 11)
  have hDerivativeIdentity_3 := eqOrNeZeroLtIffLt S hX d
  have hZIdentity := eqOrNeZeroLtIffLt S hZImpl d
  have algebraMapInProof_154 := Valuation.map_add_eq_of_lt_left (S.w d) hZIdentity
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [algebraMapInProof_154]; exact hDerivativeIdentity_3),
    algebraMapInProof_154]

theorem matrixDetFinThreeEq_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, Fin.succAbove]
  ring

theorem maxBound_112 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ S.finsuppStrictBound 2 * x) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c k) ≤
      max (S.finsuppStrictBound 2 * x) (S.finsuppStrictBound 2 ^ 3 * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := subLePow_5 D S.finsuppStrictBound S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 0))
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c k) ≤ S.finsuppStrictBound 2 * x * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    rw [scaledMinorValuationRatio, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [h8Impl, ← mul_assoc] at hB
  have e : scaledDifferentialMinor D (S.δ d) c k = scaledDifferentialMinor D S.δ0 c k + (scaledDifferentialMinor D (S.δ d) c k - scaledDifferentialMinor D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem powIdentity_848 (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem nonnegativeLeUnivSup_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hpn : firstWronskianRatio D S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c)
    (hnb : eighthPowerGapRatio S.finsuppStrictBound c ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) (h23 : S.finsuppStrictBound (coordinateWronskian D c 2 3) < S.finsuppStrictBound (coordinateWronskian D c 0 1))
    (hmi : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ∧
      scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 3 ≤ S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c))
    (hbig : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) (d : S.Dir) :
    pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
  have hEps_13 := hc.ne 3
  obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  have inlInr : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr hEps_13
  have hNLeP : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm inlInr)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, firstPairValuationRatio S.finsuppStrictBound c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxWronskianRatio D S.finsuppStrictBound c = E := ⟨_, rfl⟩
  have hMaxIdentity_21 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = e * N := by
    rw [← he, firstPairValuationRatio, hN, div_mul_cancel₀ _ inlInr]
  rw [he, hE] at hpn hmi hbig
  rw [he] at hnb hem
  have h0 : S.finsuppStrictBound (c 0) ≤ e * N := hMaxIdentity_21 ▸ le_max_left _ _
  have h1 : S.finsuppStrictBound (c 1) ≤ e * N := hMaxIdentity_21 ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left hNLeP hem
  have hSubEqMvPolynomial : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [eighthPowerGapRatio, hN, div_le_iff₀ (pow_pos hNLeP 8), h4] at hnb; exact hnb
  have hB1 : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos hNLeP 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have hle2 : S.finsuppStrictBound (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, hValuationSubringEqMul_2⟩ := subIdentity_338 S.finsuppStrictBound S.small (c 2) (c 3) N hEps_13
    (by rw [h3, max_eq_right hle2]) (by rw [hSubEqMvPolynomial]; exact hB1)
  have hsub : S.finsuppStrictBound (c 2 - c 3) < S.finsuppStrictBound (c 3) := subStrictBound_13 S.finsuppStrictBound _ _ hEps_13 hValuationSubringEqMul_2
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hM0Impl : S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, maxWronskianRatio, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hISupNonnegIdentity : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← hM0Impl]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, firstWronskianRatio D S.finsuppStrictBound c = n := ⟨_, rfl⟩
  have hQ : S.finsuppStrictBound (coordinateWronskian D c 0 1) = n * N ^ 2 := by
    rw [← hn, firstWronskianRatio, hN, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hnn : pairedWronskianRatio D S.finsuppStrictBound c = n := by rw [pairedWronskianRatio, max_eq_left h23.le, ← hn, firstWronskianRatio]
  rw [hnn, h4] at hbig
  rw [hn] at hpn
  have hMaxEqBy : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.atTopAlgebraMap 0 1 (by decide))) (hISupNonnegIdentity 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hPowBound_94 : S.finsuppStrictBound (coordinateWronskian D c 0 1) < S.finsuppStrictBound (coordinateWronskian D c r.1 r.2) := by
    rw [hQ, hM0Impl]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos hNLeP 2)
  have hd0Impl : S.w d (c 0) < maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact eqOrNeZeroLtIffLt S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have hd1Impl : S.w d (c 1) < maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact eqOrNeZeroLtIffLt S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have hd2Impl : S.w d (c 2) = maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact Valuation.map_eq_of_sub_lt _ (eqOrNeZeroLtIffLt S hsub d)
  have hSubIdentity_22 : S.w d (c 2 - c 3) < maxCoordinateValuation (S.w d) c := by rw [← hD3EqAdd d]; exact eqOrNeZeroLtIffLt S hsub d
  obtain ⟨fractionRingAlgebraMap, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
  have hUnivIdentity_33 : ∀ i j, S.w d (coordinateWronskian D c i j) ≤ S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have symbolInProof_5 : S.w d (coordinateWronskian D c 0 1) < S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) :=
    lt_of_lt_of_le (eqOrNeZeroLtIffLt S hPowBound_94 d) (hUnivIdentity_33 _ _)
  have hEps_14 : S.w d (coordinateWronskian D c 2 3) < S.w d (coordinateWronskian D c 0 1) := eqOrNeZeroLtIffLt S h23 d
  have hAevalIdentity_7 := ltOfLeOfLtZeroLeEq D (S.w d) c _ _ (hD3EqAdd d) hd0Impl hd1Impl hSubIdentity_22 hUnivIdentity_33 symbolInProof_5
    (hEps_14.trans symbolInProof_5) fractionRingAlgebraMap.1 fractionRingAlgebraMap.2 rfl
  have hfull : ∀ i j, S.w d (coordinateWronskian D c i j) = S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) →
      S.finsuppStrictBound (coordinateWronskian D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (hISupNonnegIdentity i j) (not_lt.mp fun hlt => ?_)
    rw [← hM0Impl] at hlt
    have := lt_of_lt_of_le (eqOrNeZeroLtIffLt S hlt d) (hUnivIdentity_33 _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have hProdNeZeroIffDistinct : maxCoordinateValuation (S.w d) c ≠ 0 := by
    rw [← hD3EqAdd d]; exact (Valuation.ne_zero_iff _).mpr hEps_13
  have sideInProof_7 : ∀ k, scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ S.finsuppStrictBound 2 * (e * E) →
      S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c k) ≤ max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := maxBound_112 S c hc k d _ hk
    rwa [hE, hN] at this
  rw [pairedWronskianRatio, max_eq_left hEps_14.le, maxWronskianRatio, hrd]
  rcases hAevalIdentity_7 with hLe_131 | hPowBound_90
  · have hk : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 c) ≤ univSup_4 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [derivativeEqEquivPerm, equivPerm_51, finCasesMaxCommEq]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = maxCoordinateValuation (S.w d) c from ha) (ne_of_lt hd1Impl)
    · have hm : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) (equivPermLam 1 c) 2) ≤
          max (S.finsuppStrictBound 2 * (e * E)) (S.finsuppStrictBound 2 ^ 3 * E) * N ^ 3 := by
        rw [matrixDetFinThreeEq_7, Valuation.map_neg]; exact sideInProof_7 3 hmi.2
      have hQ' : S.finsuppStrictBound (coordinateWronskian D (equivPermLam 1 c) 0 1) = n * N ^ 2 := by
        show S.finsuppStrictBound (coordinateWronskian D c 1 0) = _
        rw [← hQ, show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
      have hB' : S.finsuppStrictBound (eighthPowerDifference (equivPermLam 1 c)) ≤ S.finsuppStrictBound 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.finsuppStrictBound (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -eighthPowerDifference c by simp only [eighthPowerDifference]; ring, Valuation.map_neg]
        exact hB
      rw [equivPermEqPow_11 S (S.δ d) (equivPermLam 1 c) d N e E n hNLeP hMaxEqBy hem.le h1 h3 h2 hm
        (hfull 0 2 hLe_131) hQ' hB' hbig]
      have ePImpl : S.w d (coordinateWronskian D (equivPermLam 1 c) 1 3) = S.w d (coordinateWronskian D c fractionRingAlgebraMap.1 fractionRingAlgebraMap.2) := hLe_131
      have eQImpl : S.w d (coordinateWronskian D (equivPermLam 1 c) 0 1) = S.w d (coordinateWronskian D c 0 1) := by
        show S.w d (coordinateWronskian D c 1 0) = _
        rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
      have e2 : S.w d (equivPermLam 1 c 2) = maxCoordinateValuation (S.w d) c := hD3EqAdd d
      have e3Impl : S.w d (equivPermLam 1 c 3) = maxCoordinateValuation (S.w d) c := hd2Impl
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, ePImpl, eQImpl, e2, e3Impl]
      exact powIdentity_848 _ _ _ hProdNeZeroIffDistinct
    · exact absurd (show S.w d (c 3) = maxCoordinateValuation (S.w d) c from hD3EqAdd d) hb
  · have hk : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 c) ≤ univSup_4 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 0)
    have hk0Impl : derivativeInProof_2 D (S.w d) (S.δ d) c ≤ univSup_4 D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) hk0Impl
    rw [derivativeEqEquivPerm, equivPerm_51]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt hd0Impl)
    · rw [equivPermEqPow_11 S (S.δ d) c d N e E n hNLeP hMaxEqBy hem.le h0 h2 h3 (sideInProof_7 2 hmi.1)
        (hfull 1 3 hPowBound_90) hQ hB hbig]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hPowBound_90, hd2Impl, hD3EqAdd d]
      exact powIdentity_848 _ _ _ hProdNeZeroIffDistinct

theorem addEqZero_37 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * coordinateWronskian D c j k - c j * coordinateWronskian D c i k + c k * coordinateWronskian D c i j = 0 := by
  simp only [coordinateWronskian]; ring

theorem valuationMapNegEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (coordinateWronskian D c j i) = u (coordinateWronskian D c i j) := by
  rw [show coordinateWronskian D c j i = -coordinateWronskian D c i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]

theorem valueEqZero_1076 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : coordinateWronskian D c i i = 0 := by
  simp only [coordinateWronskian]; ring

theorem xBound_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (h01Impl : u (coordinateWronskian D c 0 1) ≤ X) (h12 : u (coordinateWronskian D c 1 2) ≤ X) (h13 : u (coordinateWronskian D c 1 3) ≤ X)
    (h23 : u (coordinateWronskian D c 2 3) ≤ X) (hAddSubgroupBound : u (coordinateWronskian D c 0 2) ≤ X) (hAddNeZero_2 : u (coordinateWronskian D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (coordinateWronskian D c q.1 q.2) ≤ X := by
  have hMulMemAdjoin : ∀ i j, u (coordinateWronskian D c j i) = u (coordinateWronskian D c i j) := valuationMapNegEq_10 D u c
  have hd : ∀ i, u (coordinateWronskian D c i i) ≤ X := fun i => by rw [valueEqZero_1076]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact h01Impl | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h12 | exact h13 | exact h23
    | exact (hMulMemAdjoin 0 1).trans_le h01Impl | exact (hMulMemAdjoin 0 2).trans_le hAddSubgroupBound
    | exact (hMulMemAdjoin 0 3).trans_le hAddNeZero_2 | exact (hMulMemAdjoin 1 2).trans_le h12
    | exact (hMulMemAdjoin 1 3).trans_le h13 | exact (hMulMemAdjoin 2 3).trans_le h23

theorem powBoundInProof_1187 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < firstPairValuationRatio w c) (hE : 0 < maxWronskianRatio D w c)
    (algebraMapInProof_156 : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 := by
  have hpos : weightedWronskianRatio D w c ≤ maxNonnegative_3 D w δ c := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have hb0Impl : 0 < eighthPowerGapRatio w c := lt_of_le_of_lt zero_le' hb
  simp only [weightedWronskianRatio] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤
      (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) hb0Impl)]
    exact le_trans hpos algebraMapInProof_156
  have : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 < maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by
    calc maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2
        ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := key
      _ = (w 4 * firstPairValuationRatio w c ^ 8) * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
          refine mul_lt_mul_of_pos_right ?_ hb0Impl
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem equivPermIdentity_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    equivPerm_8 D δ (equivPermLam 1 c) = (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)) +
      (c 1 ^ 7 * scaledDifferentialMinor D δ c 3 ^ 2 - coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2))) / c 3 ^ 14 := by
  have hmi : scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, equivPermLam, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [equivPerm_8, hmi]
  simp only [equivPermLam, eighthPowerDifference, coordinateWronskian]
  simp
  ring

theorem equivPermEqPow_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    equivPerm_6 D δ (equivPermLam 3 c) = (scaledDifferentialMinor D δ c 3 ^ 2 + c 2 * c 1 * coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1) / c 3 ^ 7 := by
  have hmi : scaledDifferentialMinor D δ (equivPermLam 3 c) 0 = -scaledDifferentialMinor D δ c 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, equivPermLam, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [equivPerm_6, hmi]
  simp only [equivPermLam, coordinateWronskian]
  simp
  ring

theorem nonnegativeLeUnivSup_3 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 c)
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) ^ 2)
    (hbig : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c)
    (h13 : S.finsuppStrictBound (coordinateWronskian D c 1 3) < maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) (d : S.Dir)
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) c)
    (hd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2) :
    pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
  have := charZeroInProof_11 (K := K) (F := F)
  have hNeInProof : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, lamInProof_82⟩ := valuationMaxEq_2 S c hc hem
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have hNLeP : 0 < N := h3 ▸ hpos _ (hNeInProof 3)
  have inlInr : N ≠ 0 := hNLeP.ne'
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = μ := ⟨_, rfl⟩
  have hValuation_4 : firstPairValuationRatio S.finsuppStrictBound c = μ / N := by rw [firstPairValuationRatio, hN, hμ]
  have hPowEqDivPow_2 : μ < N := by have h := hem; rwa [hValuation_4, div_lt_one₀ hNLeP] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (hNeInProof 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have hEquivIdentity_6 : maxWronskianRatio D S.finsuppStrictBound c = E / N ^ 2 := by rw [maxWronskianRatio, hN, hE]
  have hEps_2 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hMaxEqBy : 0 < E := lt_of_lt_of_le (hpos _ (hc.atTopAlgebraMap 0 2 (by decide))) (hEps_2 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos hNLeP 2
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 4 * μ ^ 8 := by
    have h := powBoundInProof_1187 D S.finsuppStrictBound S.δ0 c (by rw [hValuation_4]; exact div_pos hμp hNLeP)
      (by rw [hEquivIdentity_6]; exact div_pos hMaxEqBy hN2) algebraMapInProof_156
    rw [eighthPowerGapRatio, hN, hValuation_4] at h
    field_simp at h

    exact h
  have h4 : S.finsuppStrictBound 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.finsuppStrictBound 2 := mul_one _
      _ < 1 := h2
  have hOneBound_37 : 0 < S.finsuppStrictBound 4 := hpos _ (by norm_num)
  have hEquivPermEqMapDiv : S.finsuppStrictBound (eighthPowerDifference c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.finsuppStrictBound 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨hLe_118, hR1Bound, -⟩ := subIdentity_338 S.finsuppStrictBound h2 (c 0) (c 1) μ (hNeInProof 1) hμ hEquivPermEqMapDiv
  have hEquivPermEqUnfold : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    simp only [eighthPowerDifference]; linear_combination (-1 : F) * hc.eq
  have hEquivPermEqLtTrans : S.finsuppStrictBound (eighthPowerDifference c) < N ^ 8 := lt_trans hEquivPermEqMapDiv (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num))
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨coreInProof_93, -, -⟩ :=
    subIdentity_338 S.finsuppStrictBound h2 (c 2) (c 3) N (hNeInProof 3) hMaxEqDivEqOneIffEq (by rw [hEquivPermEqUnfold]; exact hEquivPermEqLtTrans)
  have hunitInProof_6 := hq
  rw [ToMultisetCondition, if_pos hem] at hunitInProof_6
  have hByIdentity_253 : S.finsuppStrictBound (coordinateWronskian D c 0 1) < E := by
    have h := lt_of_lt_of_le hunitInProof_6.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (maxWronskianRatio D S.finsuppStrictBound c)))
    rw [firstWronskianRatio, hN, hEquivIdentity_6] at h
    field_simp at h
    exact h
  have hByIdentity_830 : S.finsuppStrictBound (coordinateWronskian D c 1 3) < E := by
    rw [hEquivIdentity_6, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have hCardEqBy_7 : S.finsuppStrictBound 4 * μ ^ 2 * E <
      max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 2 3)) * N ^ 2 := by
    have h := hbig
    rw [hValuation_4, hEquivIdentity_6, pairedWronskianRatio, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have hPowBound_94 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1) := hpos _ (hc.atTopAlgebraMap 0 1 (by decide))
  have hI2 := powEqEquivPerm_9 D c hc.eq
  have h23 : S.finsuppStrictBound (coordinateWronskian D c 2 3) < S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    rw [max_eq_right hgeImpl] at hCardEqBy_7
    have hPowBound_93 : 0 < S.finsuppStrictBound (coordinateWronskian D c 2 3) := lt_of_lt_of_le hPowBound_94 hgeImpl
    have hL : S.finsuppStrictBound (c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3) = N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, coreInProof_93, hR1Bound]
    have hA : S.finsuppStrictBound (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) < N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, hLe_118, h3]
      calc μ ^ 7 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ μ ^ 7 * N * S.finsuppStrictBound (coordinateWronskian D c 2 3) := mul_le_mul' le_rfl hgeImpl
        _ < N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ hPowBound_93
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num)) (mul_pos hμp hNLeP)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.finsuppStrictBound (eighthPowerDifference c * coordinateWronskian D c 1 3) ≤ S.finsuppStrictBound 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (hEps_2 1 3)
    have hsum : c 2 ^ 7 * c 1 * coordinateWronskian D c 2 3 = c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ S.finsuppStrictBound 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.finsuppStrictBound (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.finsuppStrictBound 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.finsuppStrictBound 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.finsuppStrictBound 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.finsuppStrictBound (coordinateWronskian D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right hCardEqBy_7 (mul_pos (pow_pos hNLeP 5) hμp)
        _ = N ^ 7 * μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.finsuppStrictBound 4 * μ ^ 8 * E := hL2
        _ = S.finsuppStrictBound 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at hCardEqBy_7
  have hSymbol_17 : S.finsuppStrictBound (coordinateWronskian D c 2 3) < E := h23.trans hByIdentity_253
  have hByIdentity_728 : S.finsuppStrictBound (coordinateWronskian D c 1 2) < E := by
    have e : c 3 * coordinateWronskian D c 1 2 = c 2 * coordinateWronskian D c 1 3 - c 1 * coordinateWronskian D c 2 3 := by
      linear_combination addEqZero_37 D c 1 2 3
    have h : S.finsuppStrictBound (c 3 * coordinateWronskian D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, coreInProof_93]; exact mul_lt_mul_of_pos_left hByIdentity_830 hNLeP
      · rw [Valuation.map_mul, hR1Bound]
        calc μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ N * S.finsuppStrictBound (coordinateWronskian D c 2 3) := mul_le_mul' hPowEqDivPow_2.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left hSymbol_17 hNLeP
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hMulEqBy_271 : S.finsuppStrictBound (c 2 * coordinateWronskian D c 0 3 - c 3 * coordinateWronskian D c 0 2) < N * E := by
    have e : c 2 * coordinateWronskian D c 0 3 - c 3 * coordinateWronskian D c 0 2 = c 0 * coordinateWronskian D c 2 3 := by
      linear_combination -(addEqZero_37 D c 0 2 3)
    rw [e, Valuation.map_mul, hLe_118]
    calc μ * S.finsuppStrictBound (coordinateWronskian D c 2 3) ≤ N * S.finsuppStrictBound (coordinateWronskian D c 2 3) := mul_le_mul' hPowEqDivPow_2.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left hSymbol_17 hNLeP
  have hEps_11 : S.finsuppStrictBound (coordinateWronskian D c 0 2) = E := by
    rcases (hEps_2 0 3).lt_or_eq with hLtOrEq_3 | hLtOrEq_2
    · rcases (hEps_2 0 2).lt_or_eq with hLtOrEq | hPowIdentity_353
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (S.finsuppStrictBound (coordinateWronskian D c 1 2)))
            (max (S.finsuppStrictBound (coordinateWronskian D c 1 3)) (max (S.finsuppStrictBound (coordinateWronskian D c 2 3))
              (max (S.finsuppStrictBound (coordinateWronskian D c 0 2)) (S.finsuppStrictBound (coordinateWronskian D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt hByIdentity_253 hByIdentity_728)
          (max_lt hByIdentity_830 (max_lt hSymbol_17 (max_lt hLtOrEq hLtOrEq_3)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => xBound_23 D S.finsuppStrictBound c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact hPowIdentity_353
    · have h1 : S.finsuppStrictBound (c 2 * coordinateWronskian D c 0 3) = N * E := by rw [Valuation.map_mul, coreInProof_93, hLtOrEq_2]
      have h2' := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (x :=     c 2 * coordinateWronskian D c 0 3) (y := c 3 * coordinateWronskian D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         hMulEqBy_271)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ inlInr h2'

  have hd2Impl : S.w d 2 < 1 := by rw [charZeroTwoNeZeroEq]; exact S.small
  obtain ⟨argInProof_2, hNdImpl⟩ : ∃ argInProof_2, maxCoordinateValuation (S.w d) c = argInProof_2 := ⟨_, rfl⟩
  have hArgIdentity_6 : S.w d (c 3) = argInProof_2 := (lamInProof_82 d).trans hNdImpl
  have hArgIdentity_11 : 0 < argInProof_2 := hArgIdentity_6 ▸ hpos _ (hNeInProof 3)
  have hAddLePow_3 : ∀ i, S.w d (c i) ≤ argInProof_2 := fun i =>
    hNdImpl ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have hDir_7 : S.w d (c 2 ^ 8 - c 3 ^ 8) < argInProof_2 ^ 8 := by
    rw [← hArgIdentity_6, ← map_pow]
    apply eqOrNeZeroLtIffLt S _ d
    rw [hEquivPermEqUnfold, map_pow, h3]; exact hEquivPermEqLtTrans
  obtain ⟨h2InProof_3, -, -⟩ := subIdentity_338 (S.w d) hd2Impl (c 2) (c 3) argInProof_2 (hNeInProof 3)
    (by rw [hArgIdentity_6]; exact max_eq_right (hAddLePow_3 2)) hDir_7
  have lamInProof_83 : S.w d (c 1) < argInProof_2 := by
    rw [← hArgIdentity_6]; apply eqOrNeZeroLtIffLt S _ d; rw [hR1Bound, h3]; exact hPowEqDivPow_2
  have symbolInProof_5 : S.w d (coordinateWronskian D c 0 1) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hByIdentity_253.trans_eq hEps_11.symm) d
  have hPowEqDivLeDivOfNonnegLeft : S.w d (coordinateWronskian D c 1 2) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hByIdentity_728.trans_eq hEps_11.symm) d
  have hPowEqDivLeDivOfNonnegLeft_2 : S.w d (coordinateWronskian D c 1 3) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hByIdentity_830.trans_eq hEps_11.symm) d
  have symbolInProof_8 : S.w d (coordinateWronskian D c 2 3) < S.w d (coordinateWronskian D c 0 2) := eqOrNeZeroLtIffLt S (hSymbol_17.trans_eq hEps_11.symm) d
  have hEps_12 : S.w d (coordinateWronskian D c 0 3) = S.w d (coordinateWronskian D c 0 2) := by
    have hlt : S.w d (c 2 * coordinateWronskian D c 0 3 - c 3 * coordinateWronskian D c 0 2) < S.w d (c 3 * coordinateWronskian D c 0 2) := by
      apply eqOrNeZeroLtIffLt S _ d
      rw [Valuation.map_mul, h3, hEps_11]; exact hMulEqBy_271
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, h2InProof_3, hArgIdentity_6] at h
    exact mul_left_cancel₀ hArgIdentity_11.ne' h
  have hSymbol : maxWronskianRatio D (S.w d) c ≤ S.w d (coordinateWronskian D c 0 2) / argInProof_2 ^ 2 := by
    rw [maxWronskianRatio, hNdImpl]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => xBound_23 D (S.w d) c _
      symbolInProof_5.le hPowEqDivLeDivOfNonnegLeft.le hPowEqDivLeDivOfNonnegLeft_2.le symbolInProof_8.le le_rfl hEps_12.le q) zero_le
  have hSymbol_6 : pairedWronskianRatio D (S.w d) c = S.w d (coordinateWronskian D c 0 1) / argInProof_2 ^ 2 := by
    rw [pairedWronskianRatio, hNdImpl, max_eq_left (eqOrNeZeroLtIffLt S h23 d).le]
  have hLHS : pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤
      S.w d (coordinateWronskian D c 0 1) / argInProof_2 ^ 2 * (S.w d (coordinateWronskian D c 0 2) / argInProof_2 ^ 2) := by
    rw [hSymbol_6]; exact mul_le_mul' le_rfl hSymbol
  have algebraMapInProof_177 : ∀ k, derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c) ≤ univSup_4 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ k)
  have hk1Impl : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 c) = argInProof_2 * S.w d (equivPerm_8 D (S.δ d) (equivPermLam 1 c)) := by
    rw [derivativeEqEquivPerm, finCasesMaxCommEq, hNdImpl, equivPerm_51, finCasesMaxCommEq, hNdImpl,
      if_neg (show ¬ S.w d (equivPermLam 1 c 0) = argInProof_2 from lamInProof_83.ne),
      if_pos (show S.w d (equivPermLam 1 c 2) = argInProof_2 from hArgIdentity_6)]
  have hk3 : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 3 c) = argInProof_2 * S.w d (equivPerm_6 D (S.δ d) (equivPermLam 3 c)) := by
    rw [derivativeEqEquivPerm, finCasesMaxCommEq, hNdImpl, equivPerm_51, finCasesMaxCommEq, hNdImpl,
      if_pos (show S.w d (equivPermLam 3 c 0) = argInProof_2 from hArgIdentity_6)]

  obtain ⟨m, hm⟩ : ∃ m, scaledDifferentialMinor D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have hM0Impl : S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) =
      E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      coreInProof_93, hEps_11]
  have hMdImpl : S.w d (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) =
      S.w d (coordinateWronskian D c 0 2) * (argInProof_2 ^ 8 * argInProof_2 * S.w d (coordinateWronskian D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hArgIdentity_6,
      h2InProof_3]
  by_cases hcaseImpl : S.finsuppStrictBound (c 1 ^ 7 * m ^ 2) < S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)))
  ·
    have hE2Impl : S.finsuppStrictBound (coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)) <
        S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) := by
      rw [hM0Impl, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hEps_11, hR1Bound]
      apply mul_lt_mul_of_pos_left _ hMaxEqBy
      calc S.finsuppStrictBound (eighthPowerDifference c) * μ * E ≤ S.finsuppStrictBound 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.finsuppStrictBound 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.finsuppStrictBound (coordinateWronskian D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right hCardEqBy_7 (pow_pos hμp 7)
        _ ≤ S.finsuppStrictBound (coordinateWronskian D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hPowEqDivPow_2.le 7)
        _ = N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hR0Impl : S.finsuppStrictBound (c 1 ^ 7 * m ^ 2 - coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)) <
        S.finsuppStrictBound (-(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcaseImpl hE2Impl)
    have hPowIdentity_132 := eqOrNeZeroLtIffLt S hR0Impl d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)))
      (y := -(coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - coordinateWronskian D c 0 2 * (eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := algebraMapInProof_177 1
    rw [hk1Impl, equivPermIdentity_35, hm, Valuation.map_div, hnum, hMdImpl, map_pow, hArgIdentity_6] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, hM0Impl, Valuation.map_mul, map_pow, map_pow, hR1Bound] at hcaseImpl
    have hp0 : 0 < N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := mul_pos hN2 (mul_pos hMaxEqBy hPowBound_94)
    have hmi : N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) < S.finsuppStrictBound m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) < E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by
        calc E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) ≤ μ ^ 7 * S.finsuppStrictBound m ^ 2 := hcaseImpl
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hPowEqDivPow_2 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.finsuppStrictBound (c 3 ^ 2 * (coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1)) < S.finsuppStrictBound (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, hEps_11]; exact hmi
    have h2InProof_4 : S.finsuppStrictBound (c 2 * c 1 * coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1) < S.finsuppStrictBound (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, coreInProof_93, hR1Bound, hEps_11]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.finsuppStrictBound (coordinateWronskian D c 0 1) = (μ * N) * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hPowEqDivPow_2 hNLeP) (mul_pos hMaxEqBy hPowBound_94)
        _ = N ^ 2 * (E * S.finsuppStrictBound (coordinateWronskian D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1)
      (by rw [add_sub_cancel_left]; exact eqOrNeZeroLtIffLt S h2InProof_4 d)
    have hk := algebraMapInProof_177 3
    rw [hk3, equivPermEqPow_2, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), hArgIdentity_6] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (coordinateWronskian D c 0 1) / argInProof_2 ^ 2 * (S.w d (coordinateWronskian D c 0 2) / argInProof_2 ^ 2) =
        argInProof_2 * (S.w d (c 3 ^ 2 * (coordinateWronskian D c 0 2 * coordinateWronskian D c 0 1)) / argInProof_2 ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, hArgIdentity_6]
          field_simp
      _ ≤ argInProof_2 * (S.w d (m ^ 2) / argInProof_2 ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (eqOrNeZeroLtIffLt S h1 d).le zero_le)

theorem xIdentity_136 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i; fin_cases i <;> rfl

theorem xIdentityEq_3 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    subMemSubmodule a ζ (q.1, !q.2) = existsFrameFlat (subMemSubmodule a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [subMemSubmodule, resultantIffRoots, xIdentity_136]

theorem simpAllEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : subMemSubmodule a ζ (q.1, s) = subMemSubmodule a ζ q ∨ subMemSubmodule a ζ (q.1, s) = existsFrameFlat (subMemSubmodule a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, xIdentityEq_3]

theorem univIdentity_57 (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [univEqMax_6, univEqMax_6]
  exact max_comm _ _

theorem addIdentity_1002 {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    equivPermLam k (existsFrameFlat x) = equivPermLam (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem univSupIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    univSup_4 D v δ (existsFrameFlat x) = univSup_4 D v δ x := by
  unfold univSup_4
  simp only [addIdentity_1002]
  exact univIdentity_57 (fun k => derivativeInProof_2 D v δ (equivPermLam k x))

theorem addIdentity_929 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (existsFrameFlat x) k = scaledDifferentialMinor D δ x (k + 2) := by
  unfold scaledDifferentialMinor
  congr 1
  fin_cases k <;>
    simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove, Fin.lt_def] <;> ring

theorem addIdentityUnivIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat x) = maxScaledMinorRatio D w δ x := by
  have e : scaledMinorValuationRatio D w δ (existsFrameFlat x) = fun k => scaledMinorValuationRatio D w δ x (k + 2) := by
    funext k
    simp only [scaledMinorValuationRatio, addIdentity_929, epsEq_3]
  rw [maxScaledMinorRatio, maxScaledMinorRatio, e, univIdentity_57]

theorem equivPermMatrixEq {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat x) = eighthPowerGapRatio w x := by
  have e : eighthPowerDifference (existsFrameFlat x) = eighthPowerDifference x := by
    simp only [eighthPowerDifference, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [eighthPowerGapRatio, eighthPowerGapRatio, e, epsEq_3]

theorem oneBound_406 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    firstPairValuationRatio v c ≤ 1 := by
  rcases eq_or_ne (maxCoordinateValuation v c) 0 with h | h
  · rw [firstPairValuationRatio, h, div_zero]; exact zero_le'
  · rw [firstPairValuationRatio, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), maxCoordinateValuation, univEqMax_6]
    exact le_max_left _ _

theorem ifNegLeAntisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ firstPairValuationRatio w c < 1) (hR : ToMultisetCondition D w δ c) :
    ToMultisetCondition D w δ (existsFrameFlat c) := by
  rw [ToMultisetCondition, if_neg hem] at hR
  obtain ⟨valuationCondition_95, hnb, hnn, hjm⟩ := hR
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := le_antisymm (oneBound_406 w c) (not_lt.mp hem)
  have hna : ¬ firstPairValuationRatio w (existsFrameFlat c) < 1 := by rw [valuationCondition_95]; exact lt_irrefl 1
  rw [ToMultisetCondition, if_neg hna, xIdentity_136, equivPermMatrixEq w c heq,
    nonnegativeIdentity_9, finCasesLeAntisymmEq, addIdentityUnivIdentityEq]
  exact ⟨hUnfoldIdentity_7, hnb, hnn, hjm⟩

theorem notValuationPosIff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c)
    (hem : firstPairValuationRatio S.finsuppStrictBound c < 1) (d : S.Dir) : ¬ ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat c) := by
  obtain ⟨h3, hD3EqAdd⟩ := valuationMaxEq_2 S c hc hem
  have hn0Impl : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < S.finsuppStrictBound (c 3) := by
    rw [h3]; exact (div_lt_one₀ hn0Impl).mp hem
  have hd0Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_left _ _) h01Impl) d
  have hd1Impl := eqOrNeZeroLtIffLt S (lt_of_le_of_lt (le_max_right _ _) h01Impl) d
  have hnd : (0 : Γ) < maxCoordinateValuation (S.w d) c := by
    rw [← hD3EqAdd d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) c < 1 := by
    rw [firstPairValuationRatio, div_lt_one₀ hnd, ← hD3EqAdd d]; exact max_lt hd0Impl hd1Impl
  have hByIdentity_472 : ¬ firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 := by
    intro h
    rw [firstPairValuationRatio, epsEq_3, div_lt_one₀ hnd, ← hD3EqAdd d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [ToMultisetCondition, if_neg hByIdentity_472, xIdentity_136] at hR
  rw [hR.1] at hLeAntisymmIdentity_6
  exact lt_irrefl _ hLeAntisymmIdentity_6

theorem algebraMapBound_53 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) →
      ¬ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤
        max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s))) (S.finsuppStrictBound 2 * X) := by
  intro d s hInsertNotMem epsInProof_15
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValueNonneg_47 := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := hValueNonneg_47.1
  have hA := algebraMapLeX_3 hC hT K F D S a z X hz hs hB q hq d s hInsertNotMem epsInProof_15
  have hCardBound_12 := simpAllEq a (algebraMap K F z) q s
  have algebraMapInProof_177 : univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (q.1, s)) =
      univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
    rcases hCardBound_12 with h | h
    · rw [h]
    · rw [h, univSupIdentity_7]
  rw [algebraMapInProof_177]
  refine le_trans ?_ (le_max_left _ _)
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hNonnegativeEqBy_4 : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    rw [← residueEqZero_2, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) hbig
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    rw [maxCoordinateValuation, univEqMax_6]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound c < 1
  · have hq' := hq
    rw [ToMultisetCondition, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : subMemSubmodule a (algebraMap K F z) (q.1, s) = c := by
      rcases hCardBound_12 with h | h
      · exact h
      · exact absurd (h ▸ hInsertNotMem) (notValuationPosIff S c hscImpl hem d)
    rw [hsq] at hInsertNotMem epsInProof_15
    have hPowBound_90 : S.finsuppStrictBound (coordinateWronskian D c 1 3) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hn0Impl)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le hPowBound_90 with h13 | h13
    · obtain ⟨hnb, h23, hPowEqPowLePowLeft_12, hPowEqBy_259⟩ :=
        powBoundInProof_1526 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity c hscImpl hem hpn algebraMapInProof_156 hNonnegativeEqBy_4 h13
      exact nonnegativeLeUnivSup_2 S c hscImpl hem hpn hnb h23 ⟨hPowEqPowLePowLeft_12, hPowEqBy_259⟩ hNonnegativeEqBy_4 d
    · exact nonnegativeLeUnivSup_3 hR K F D S c hscImpl hem hq algebraMapInProof_156 hNonnegativeEqBy_4 h13 d hInsertNotMem epsInProof_15
  · have hq' := hq
    rw [ToMultisetCondition, if_neg hem] at hq'
    obtain ⟨valuationCondition_95, hnb, hnn, -⟩ := hq'
    have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_406 _ _) (not_lt.mp hem)
    have hRLeA : ToMultisetCondition D S.finsuppStrictBound S.δ0 (existsFrameFlat c) := ifNegLeAntisymm D S.finsuppStrictBound S.δ0 c hscImpl.eq hem hq
    have hq2Impl : subMemSubmodule a (algebraMap K F z) (q.1, !q.2) = existsFrameFlat c := xIdentityEq_3 _ _ q
    have hLeSuccOfLeIdentity : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, !q.2)) := by rw [hq2Impl]; exact hRLeA
    have hz2 := ((hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs (q.1, !q.2)).2 hLeSuccOfLeIdentity).1
    have hz1Impl := (hValueNonneg_47.2 hq).1
    have hzzImpl : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) = maxNonnegative_3 D S.finsuppStrictBound S.δ0 c := by
      rw [← hq2Impl, ← hz2, hz1Impl]
    have hMaxNonnegativeEqBy_6 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) ^ 2 := by
      rw [hUnfoldIdentity_7, one_mul] at algebraMapInProof_156; exact algebraMapInProof_156
    have hmi := mulBoundInProof_289 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity c hscImpl hUnfoldIdentity_7 valuationCondition_95 hnb hnn hMaxNonnegativeEqBy_6
      (by rw [hzzImpl]; exact hMaxNonnegativeEqBy_6)
    have hE : 0 < maxWronskianRatio D S.finsuppStrictBound c := by
      rw [maxWronskianRatio]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hscImpl.atTopAlgebraMap 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr hn0Impl) 2)
    have h2 : (0 : Γ) < S.finsuppStrictBound 2 := by
      have := charZeroInProof_11 (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ X ^ 2 := by
      rw [← hz1Impl]; exact hB.2.2.1
    have hlt := mulLtNonnegative D S.finsuppStrictBound S.δ0 c X hUnfoldIdentity_7 hE h2 hX (residueEqZero_2 ▸ hbig) algebraMapInProof_156
    rw [hUnfoldIdentity_7, one_mul] at hNonnegativeEqBy_4
    exact nonnegativeLeUnivSup S c hscImpl hUnfoldIdentity_7 valuationCondition_95 hnb hnn hlt hmi hNonnegativeEqBy_4 d

end OfLexInjMaxMulMulLeftTheory

theorem powEqAlgebraMap_22 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  exact powEqAlgebraMap_14 hC hT K F D S a z X hz hs hB hbig q hq algebraMapInProof_156 residueEqZero_2
    (OfLexInjMaxMulMulLeftTheory.algebraMapBound_53 hR hC hT K F D S a z X hz hs hB hbig q hq algebraMapInProof_156 residueEqZero_2)

def toFunToLex_4 : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def withZeroMap_7 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_4)

theorem monotoneInProof_56 : Monotone withZeroMap_7 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [withZeroMap_7, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem multiplicativeIdentity_43 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    withZeroMap_7 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem xIdentity_146 {x : Γ} (h : primrecSucc x = 0) : withZeroMap_7 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [multiplicativeIdentity_43]
    simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem withZeroNeZeroIffExistsEq_10 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) :
    withZeroMap_7 x = withZeroMap_7 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [multiplicativeIdentity_43, multiplicativeIdentity_43, h]

theorem valuationNeZeroIffEq_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : withZeroMap_7 (S.w d g) = withZeroMap_7 (S.finsuppStrictBound g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact withZeroNeZeroIffExistsEq_10 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem monotoneIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) : S.finsuppStrictBound.map withZeroMap_7 monotoneInProof_56 = S.finsuppStrictBound :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact xIdentity_146 (S.hPrimrecSuccEqZero g)

theorem monotoneIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : (S.w d).map withZeroMap_7 monotoneInProof_56 = S.finsuppStrictBound :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, valuationNeZeroIffEq_8]; exact xIdentity_146 (S.hPrimrecSuccEqZero g)

theorem monotoneIdentity_5 {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    withZeroMap_7 (v g) = v.map withZeroMap_7 monotoneInProof_56 g := rfl

theorem monotoneIdentity_6 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (maxCoordinateValuation v x) = maxCoordinateValuation (v.map withZeroMap_7 monotoneInProof_56) x := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_56 rfl]
  rfl

theorem monotoneIdentity_9 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (firstPairValuationRatio v x) = firstPairValuationRatio (v.map withZeroMap_7 monotoneInProof_56) x := by
  unfold firstPairValuationRatio
  rw [map_div₀, monotoneInProof_56.map_max, monotoneIdentity_6]
  rfl

theorem monotoneIdentity_7 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (eighthPowerGapRatio v x) = eighthPowerGapRatio (v.map withZeroMap_7 monotoneInProof_56) x := by
  unfold eighthPowerGapRatio
  rw [map_div₀, map_pow, monotoneIdentity_6]
  rfl

theorem monotoneIdentity_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (maxWronskianRatio D v x) = maxWronskianRatio D (v.map withZeroMap_7 monotoneInProof_56) x := by
  unfold maxWronskianRatio
  rw [map_div₀, map_pow, monotoneIdentity_6,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_56 rfl]
  rfl

theorem nonnegativeIdentity_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    withZeroMap_7 (pairedWronskianRatio D v x) = pairedWronskianRatio D (v.map withZeroMap_7 monotoneInProof_56) x := by
  unfold pairedWronskianRatio
  rw [map_div₀, map_pow, monotoneInProof_56.map_max, monotoneIdentity_6]
  rfl

theorem maxNonnegativeIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (hvImpl : v.map withZeroMap_7 monotoneInProof_56 = v) :
    withZeroMap_7 (maxNonnegative_3 D v δ x) = maxNonnegative_3 D v δ x := by
  unfold maxNonnegative_3 weightedWronskianRatio
  rw [monotoneInProof_56.map_max, monotoneInProof_56.map_max, apply_ite withZeroMap_7, map_zero]
  simp only [map_pow, map_mul, map_div₀, monotoneInProof_56.map_max, nonnegativeIdentity_18,
    monotoneIdentity_7, monotoneIdentity_20, monotoneIdentity_9, monotoneIdentity_5, hvImpl]

theorem xIdentity_205 {F : Type} (x : Fin 4 → F) : existsFrameFlat (existsFrameFlat x) = x := by
  funext i; fin_cases i <;> rfl

theorem finCasesEq_20 {F : Type} (x : Fin 4 → F) : existsFrameFlat x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem univBound_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D (existsFrameFlat y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [finCasesEq_20]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem unfoldLeAntisymmEq_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : maxWronskianRatio D v (existsFrameFlat x) = maxWronskianRatio D v x := by
  have hA : maxCoordinateValuation v (existsFrameFlat x) = maxCoordinateValuation v x := finCasesMaxCommEq v x 2
  unfold maxWronskianRatio
  rw [hA]
  congr 1
  apply le_antisymm (univBound_25 D v x)
  have h := univBound_25 D v (existsFrameFlat x)
  rwa [xIdentity_205] at h

theorem univSupIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    univSup_4 D v δ (existsFrameFlat x) = univSup_4 D v δ x := by
  have h0 : equivPermLam 0 (existsFrameFlat x) = equivPermLam 2 x := rfl
  have h1 : equivPermLam 1 (existsFrameFlat x) = equivPermLam 3 x := by funext i; fin_cases i <;> rfl
  have h2 : equivPermLam 2 (existsFrameFlat x) = equivPermLam 0 x := xIdentity_205 x
  have h3 : equivPermLam 3 (existsFrameFlat x) = equivPermLam 1 x := by funext i; fin_cases i <;> rfl
  unfold univSup_4
  simp only [univEqMax_6, h0, h1, h2, h3]
  exact max_comm _ _

theorem valuePos_273 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNeInProof : ∀ i, x i ≠ 0) : 0 < maxCoordinateValuation v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hNeInProof 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem oneBound_259 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNeInProof : ∀ i, x i ≠ 0) : firstPairValuationRatio v x ≤ 1 := by
  unfold firstPairValuationRatio
  rw [div_le_one₀ (valuePos_273 v x hNeInProof)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem valuePosUnfold {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNeInProof : ∀ i, x i ≠ 0) (h1 : firstPairValuationRatio v x < 1) (h2 : firstPairValuationRatio v (existsFrameFlat x) < 1) : False := by
  have hpos := valuePos_273 v x hNeInProof
  have hA : maxCoordinateValuation v (existsFrameFlat x) = maxCoordinateValuation v x := finCasesMaxCommEq v x 2
  unfold firstPairValuationRatio at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : maxCoordinateValuation v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := univEqMax_6
  have h2' : max (v (x 2)) (v (x 3)) < maxCoordinateValuation v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem xIdentityEq_2 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : subMemSubmodule a ζ (q.1, s) = subMemSubmodule a ζ q ∨ subMemSubmodule a ζ (q.1, s) = existsFrameFlat (subMemSubmodule a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [subMemSubmodule, resultantIffRoots, xIdentity_205]

theorem algebraMapEqUnivSup (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
      univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2InProof_3 : S.w d 2 < 1 := by
    by_contra h
    have h' := monotoneInProof_56 (not_lt.mp h)
    rw [map_one, valuationNeZeroIffEq_8, xIdentity_146 (S.hPrimrecSuccEqZero 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hEps_27, -, -⟩ := hC0Impl hq
  obtain ⟨hx0, argumentInProof⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, hfam⟩ := argumentInProof d
  obtain ⟨s', hs'⟩ := hfam q.1 ⟨q.2, hq⟩
  obtain ⟨-, carrierInProof_16⟩ := hC K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ hs (q.1, s')
  obtain ⟨hHsInProof_6, hHsInProof_15, -⟩ := carrierInProof_16 hs'
  have hCardBound_12 := xIdentityEq_2 a (algebraMap K F z) q s'
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  set c' := subMemSubmodule a (algebraMap K F z) (q.1, s') with hc'
  have hem : firstPairValuationRatio S.finsuppStrictBound c' = firstPairValuationRatio S.finsuppStrictBound c ∧ maxWronskianRatio D S.finsuppStrictBound c' = maxWronskianRatio D S.finsuppStrictBound c := by
    rcases hCardBound_12 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, unfoldLeAntisymmEq_29]⟩
      have hA : ¬ firstPairValuationRatio S.finsuppStrictBound c < 1 := by
        intro hlt
        have hdltImpl : firstPairValuationRatio (S.w d) c < 1 := by
          by_contra hgeImpl
          have h' := monotoneInProof_56 (not_lt.mp hgeImpl)
          rw [map_one, monotoneIdentity_9, monotoneIdentity_12] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 := valuePosUnfold (S.w d) c hscImpl.ne hdltImpl
        rw [h] at hs'
        unfold ToMultisetCondition at hs'
        rw [if_neg hna, xIdentity_205] at hs'
        exact absurd hs'.1 (ne_of_lt hdltImpl)
      have hq' := hq
      unfold ToMultisetCondition at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (oneBound_259 S.finsuppStrictBound c hscImpl.ne) (not_lt.mp hA)).symm
  have hnd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (firstPairValuationRatio (S.w d) c' * maxWronskianRatio D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := monotoneInProof_56 hle
    rw [← hHsInProof_6, withZeroNeZeroIffExistsEq_10 hxd hx0 hlg, hEps_27,
      maxNonnegativeIdentity_14 D S.finsuppStrictBound S.δ0 c (monotoneIdentity_11 S)] at hm
    simp only [map_pow, map_mul, monotoneIdentity_9, monotoneIdentity_20, monotoneIdentity_5,
      monotoneIdentity_12, hem.1, hem.2] at hm
    exact algebraMapInProof_156 hm
  rw [hHsInProof_15, maxNonnegativeNonnegative, if_neg hnd]
  rcases hCardBound_12 with h | h
  · rw [h]
  · rw [h, univSupIdentity_13]

theorem powEqAlgebraMap_12 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (valuationAlgebraMap_5 : ∀ mvPolynomialInProof : Fin 4, univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) → ∀ d,
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) -
        equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤
        max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := univSupEqDerivative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  refine ⟨equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq, oneIdentityMaxIdentityEq S.finsuppStrictBound a (oneIdentity_198 S.finsuppStrictBound hζ)]
    exact mul_comm _ _
  · refine eRealLeDeg S a (fun d => max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.finsuppStrictBound 2 * X)) _ 1 fun d => ?_
    refine ⟨equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)), ?_, valuationAlgebraMap_5 mvPolynomialInProof hk0Impl d⟩
    have h1 := derivativeEqEquivPerm D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))
    rw [finCasesMaxCommEq, oneIdentityMaxIdentityEq (S.w d) a (oneIdentity_198 (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, algebraMapEqUnivSup hC hT K F D S a z hz hs q hq algebraMapInProof_156 d]
    exact le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d)
      (equivPermLam k (subMemSubmodule a (algebraMap K F z) q))) (Finset.mem_univ mvPolynomialInProof)) (le_max_left _ _)

theorem equivPermStrictBound_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (hbrImpl : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - equivPerm_51 D (S.w d) S.δ0 b) < S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b))
    (hdl : S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 b - equivPerm_51 D (S.w d) (S.δ d) b) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b)) :
    S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - equivPerm_51 D (S.w d) (S.δ d) b) < S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) := by
  have h := Valuation.map_add S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - equivPerm_51 D (S.w d) S.δ0 b)
    (equivPerm_51 D (S.w d) S.δ0 b - equivPerm_51 D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt hbrImpl hdl)

def equivPerm_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  coordinateWronskian D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14

namespace OfLexInjMaxMulMulLeftTheory_2

theorem equivPermIdentity_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    equivPerm_6 D δ b - equivPerm_8 D δ b = equivPerm_46 D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have hSNeDivNeZero : (0 : Fin 4).succAbove 0 = 1 := rfl
  have subringInProof_89 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hSuccAboveIdentity : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hSuccAboveIdentity_2 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hSuccAboveIdentity_5 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hSuccAboveIdentity_3 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : equivPerm_6 D δ b - equivPerm_8 D δ b - equivPerm_46 D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [equivPerm_6, equivPerm_8, equivPerm_46, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, eighthPowerDifference, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, hSNeDivNeZero, subringInProof_89, hSuccAboveIdentity, hSuccAboveIdentity_2, hSuccAboveIdentity_5, hSuccAboveIdentity_3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem powIdentity_644 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (finsuppStrictBound w1Impl w2Impl submoduleExpSym : F)
    (heq : finsuppStrictBound ^ 2 + submoduleExpSym ^ 2 = w1Impl ^ 2 + w2Impl ^ 2) :
    (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2 = (finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) + (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym ∧
      ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ^ 2 - (finsuppStrictBound ^ 2 - w1Impl ^ 2) * (finsuppStrictBound ^ 2 - w2Impl ^ 2) =
        2 * ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2 * submoduleExpSym ^ 2 + (finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) *
          ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym + finsuppStrictBound * ((finsuppStrictBound - w1Impl) + (finsuppStrictBound - w2Impl)))) -
          4 * (finsuppStrictBound ^ 2 * ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl))) := by
  have hsq : (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 =
      2 * ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) + (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym) := by
    linear_combination (-1 : F) * heq
  have h1 : (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2 = (finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl) + (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(submoduleExpSym ^ 2)) * heq

theorem powLeMax_67 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (finsuppStrictBound w1Impl w2Impl submoduleExpSym : F) (Q : Γ) (h3 : v submoduleExpSym = Q)
    (heq : finsuppStrictBound ^ 2 + submoduleExpSym ^ 2 = w1Impl ^ 2 + w2Impl ^ 2) :
    v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ≤ max (v ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl))) (v 2 * Q ^ 2) := by
  have hidImpl := (powIdentity_644 h2 finsuppStrictBound w1Impl w2Impl submoduleExpSym heq).1
  have hy2 : v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) * v 2 = v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2)) (v ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ≤ v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * Q := by
      have h := v.map_add ((finsuppStrictBound - w1Impl) * (finsuppStrictBound - w2Impl)) ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * submoduleExpSym)
      rw [← hidImpl, map_mul (v) (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) submoduleExpSym, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have logHeightLeFinrank : v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ≤ v 2 * Q := by
      rcases eq_or_ne (v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl)) 0 with hMulNeMulNeZero_4 | hMulNeMulNeZero_4
      · rw [hMulNeMulNeZero_4]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr hMulNeMulNeZero_4)
        calc v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) = v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 :=
              (sq _).symm
          _ = v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * (v 2 * Q) := by ac_rfl
    calc v ((finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) ^ 2 / 2) ≤ v (finsuppStrictBound + submoduleExpSym - w1Impl - w2Impl) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' logHeightLeFinrank le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem mBound_48 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem powBoundInProof_1646 {F : Type} [Field F] (v : Valuation F Γ) (g y e finsuppStrictBound submoduleExpSym P R : F)
    (N M : Γ) (ht1Impl : v 2 ≤ 1) (epsInProof_14 : v (P * R) ≤ M) (htMImpl : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v finsuppStrictBound = N ^ 4)
    (hPowIdentity_11 : v submoduleExpSym = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * submoduleExpSym ^ 2 + P * R * (e * submoduleExpSym + finsuppStrictBound * (P + R))) -
      4 * (finsuppStrictBound ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have hNDistinct : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have hinImpl : v (e * submoduleExpSym + finsuppStrictBound * (P + R)) ≤ N ^ 8 := by
    rw [← hNDistinct, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, hPowIdentity_11]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * submoduleExpSym ^ 2 + P * R * (e * submoduleExpSym + finsuppStrictBound * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, hPowIdentity_11, hNDistinct]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' epsInProof_14 hinImpl
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl ht1Impl
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans htMImpl)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' ht1Impl le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (finsuppStrictBound ^ 2), map_pow, hw0, hNDistinct]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl epsInProof_14)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem powLeMax_41 {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 subringInProof_36 : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (hc2Impl : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v subringInProof_36 / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v subringInProof_36 / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, hc2Impl]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have h8Impl : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc2Impl]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), h8Impl]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v subringInProof_36 / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have hNDistinct : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ hNDistinct
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem equivPermLeMax_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hallImpl : ∀ i, v (b i) = maxCoordinateValuation v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * maxCoordinateValuation v b ^ 8)
    (hjm : maxScaledMinorRatio D v δ b ≤ maxWronskianRatio D v b) :
    maxCoordinateValuation v b * v (equivPerm_46 D δ b) ≤
      v 2 * maxWronskianRatio D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) := by
  have inlInr : 0 < maxCoordinateValuation v b := by
    rw [← hallImpl 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have ht1Impl : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = maxCoordinateValuation v b ^ 4 := fun i => by rw [map_pow, hallImpl]
  have hPowIdentity_191 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have hNDistinct : (maxCoordinateValuation v b ^ 4) ^ 2 = maxCoordinateValuation v b ^ 8 := by rw [← pow_mul]
  have hy := powLeMax_67 v h2 _ _ _ _ _ (hw 3) hPowIdentity_191
  rw [hNDistinct] at hy
  have hidImpl := (powIdentity_644 h2 _ _ _ _ hPowIdentity_191).2
  have hMatrixMembership : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ maxCoordinateValuation v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ maxCoordinateValuation v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have hplImpl : v (coordinateWronskian D b 1 3) ≤ maxWronskianRatio D v b * maxCoordinateValuation v b ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (scaledDifferentialMinor D δ b 2) ≤ maxWronskianRatio D v b * maxCoordinateValuation v b ^ 3 := by
    have h := (Finset.le_sup (f := scaledMinorValuationRatio D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold scaledMinorValuationRatio at h
    rwa [div_le_iff₀ (pow_pos inlInr 3)] at h
  have hbe : eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold eighthPowerDifference; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := mBound_48 v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * maxCoordinateValuation v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) * maxCoordinateValuation v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos inlInr 8)]
    exact le_max_left _ _
  rw [equivPerm_46, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), hidImpl]
  exact powLeMax_41 v _ _ _ _ _ _ _ _ _ _ inlInr (hallImpl 0) (hallImpl 2) hplImpl hmi hM
    (powBoundInProof_1646 v _ _ _ _ _ _ _ _ _ ht1Impl (le_max_left _ _) (le_max_right _ _) hrel hy hMatrixMembership
      (hw 0) (hw 3) hs) hH

theorem maxBound_62 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have isUnitInProof_124 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v isUnitInProof_124
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have hPowEqAlgebraMap : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left hPowEqAlgebraMap, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem maxBound_156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hallImpl : ∀ i, v (c i) = maxCoordinateValuation v c) :
    (maxWronskianRatio D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / maxCoordinateValuation v c ^ 4) (v 2)) ^ 2 ≤
             max (weightedWronskianRatio D v c) ((v 2 * maxWronskianRatio D v c ^ 2) ^ 2) ∧
      (maxWronskianRatio D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / maxCoordinateValuation v c ^ 4) (v 2)) ^ 2 ≤
        max (weightedWronskianRatio D v c) ((v 2 * maxWronskianRatio D v c ^ 2) ^ 2) := by
  have hN : maxCoordinateValuation v c ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : firstPairValuationRatio v c = 1 := by
    unfold firstPairValuationRatio
    rw [hallImpl 0, hallImpl 1, max_self, div_self hN]
  have hpos : weightedWronskianRatio D v c = (maxWronskianRatio D v c ^ 2) ^ 2 * (v (eighthPowerDifference c) / (maxCoordinateValuation v c ^ 4) ^ 2) ^ 2 /
      max (v (eighthPowerDifference c) / (maxCoordinateValuation v c ^ 4) ^ 2) (v 4) := by
    unfold weightedWronskianRatio eighthPowerGapRatio
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = maxCoordinateValuation v c ^ 4 := fun i => by rw [map_pow, hallImpl]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = eighthPowerDifference c := by
    unfold eighthPowerDifference
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = eighthPowerDifference c := by
    unfold eighthPowerDifference
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := maxBound_62 v (c 0 ^ 4) (c 1 ^ 4) (maxCoordinateValuation v c ^ 4) (maxWronskianRatio D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := maxBound_62 v (c 2 ^ 4) (c 3 ^ 4) (maxCoordinateValuation v c ^ 4) (maxWronskianRatio D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem univIdentity_106 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem succAboveSuccAboveNeEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (deletedCoordinateMinor D (a ∘ σ) (c ∘ σ) k) = v (deletedCoordinateMinor D a c (σ k)) := by
  have hNeInProof : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (hNeInProof i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let equivPerm_60 : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix equivPerm_60 id := by
    ext i j
    simp [equivPerm_60, hτ]
  unfold deletedCoordinateMinor
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign equivPerm_60) with h | h <;> simp [h]

theorem univIdentityUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxCoordinateValuation v (b ∘ σ) = maxCoordinateValuation v b ∧ maxWronskianRatio D v (b ∘ σ) = maxWronskianRatio D v b ∧ maxScaledMinorRatio D v δ (b ∘ σ) = maxScaledMinorRatio D v δ b := by
  have hA : maxCoordinateValuation v (b ∘ σ) = maxCoordinateValuation v b := univIdentity_106 (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hA]
    congr 1
    exact univIdentity_106 (fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, scaledMinorValuationRatio D v δ (b ∘ σ) k = scaledMinorValuationRatio D v δ b (σ k) := by
      intro k
      simp only [scaledMinorValuationRatio, hA]
      congr 1
      show v (4 * deletedCoordinateMinor D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * deletedCoordinateMinor D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, succAboveSuccAboveNeEq]
    unfold maxScaledMinorRatio
    rw [show scaledMinorValuationRatio D v δ (b ∘ σ) = fun k => scaledMinorValuationRatio D v δ b (σ k) from funext h]
    exact univIdentity_106 _ σ

theorem keyMaxEq {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra hNeInProof
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) hNeInProof
    have minpolyInProof_4 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have h8Impl : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, minpolyInProof_4]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, minpolyInProof_4] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem valuePosUnfoldEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : firstPairValuationRatio v c = 1)
    (h2 : firstPairValuationRatio v (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio v c < 1) : ∀ i, v (c i) = maxCoordinateValuation v c := by
  have hpos := valuePos_273 v c hc
  have hA : maxCoordinateValuation v (existsFrameFlat c) = maxCoordinateValuation v c := finCasesMaxCommEq v c 2
  unfold firstPairValuationRatio at h1 h2
  unfold eighthPowerGapRatio eighthPowerDifference at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = maxCoordinateValuation v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := keyMaxEq v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, e3Impl⟩ := keyMaxEq v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3Impl

theorem existsEquivPerm_11 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), equivPermLam k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem powIdentity_668 {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    equivPermLam k c 0 ^ 8 + equivPermLam k c 3 ^ 8 = equivPermLam k c 1 ^ 8 + equivPermLam k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem powIdentity_782 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (equivPermLam k c 0 ^ 4 - equivPermLam k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (equivPermLam k c 0 ^ 4 - equivPermLam k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem epsLe {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (hallImpl : ∀ i, v (c i) = maxCoordinateValuation v c) (hjm : maxScaledMinorRatio D v δ c < maxWronskianRatio D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = maxCoordinateValuation v (c ∘ σ)) ∧
      maxScaledMinorRatio D v δ (c ∘ σ) ≤ maxWronskianRatio D v (c ∘ σ) ∧ maxCoordinateValuation v (c ∘ σ) = maxCoordinateValuation v c ∧ maxWronskianRatio D v (c ∘ σ) = maxWronskianRatio D v c := by
  obtain ⟨h1, h2, h3⟩ := univIdentityUnfoldEq D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact hallImpl (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem equivPermIdentity_25 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : equivPerm_6 D δ ![b 0, b 2, b 1, b 3] = equivPerm_6 D δ b := by
  simp [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem maxLeY {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (hb0Impl : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (hcomapImpl : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (submoduleMatrix_8 : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, hb0Impl, hb2, max_self])
  have hValuationIdentity : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact hcomapImpl
    · rw [h]; exact submoduleMatrix_8
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left hValuationIdentity) (le_max_right _ _)) _) hle

theorem equivPermStrictBound_6 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (hPrimrecSuccEqZero_2 : v 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hallImpl : ∀ i, v (b i) = maxCoordinateValuation v b)
    (hjm : maxScaledMinorRatio D v δ b ≤ maxWronskianRatio D v b) (Y : Γ)
    (hY : maxWronskianRatio D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) ≤ Y)
    (hbig : v 2 * Y < maxCoordinateValuation v b * v (equivPerm_6 D δ b)) :
    v (equivPerm_6 D δ b - equivPerm_8 D δ b) < v (equivPerm_6 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ hPrimrecSuccEqZero_2 hap).1 b heq
  have hA := equivPermIdentity_42 D δ b hb heq hD
  have hB := equivPermLeMax_10 D v δ b h2 hb heq hallImpl hrel hjm
  rw [hA]
  by_contra hgeImpl
  have h1 : maxCoordinateValuation v b * v (equivPerm_6 D δ b) ≤ maxCoordinateValuation v b * v (equivPerm_46 D δ b) :=
    mul_le_mul_right (not_lt.mp hgeImpl) _
  have h3 : v 2 * maxWronskianRatio D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / maxCoordinateValuation v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le hbig (h1.trans (hB.trans h3)))

theorem equivPermStrictBound_9 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hxi, -, -⟩ := hC0Impl hq
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_259 S.finsuppStrictBound c hscImpl.ne) (not_lt.mp hem)
  have hq' := hq
  unfold ToMultisetCondition at hq'
  rw [if_neg hem] at hq'
  obtain ⟨valuationCondition_95, hnb, -, hjm⟩ := hq'
  have hallImpl := valuePosUnfoldEq S.finsuppStrictBound c hscImpl.ne hscImpl.eq hUnfoldIdentity_7 valuationCondition_95 hnb
  have hN := valuePos_273 S.finsuppStrictBound c hscImpl.ne
  have hMaxIdentity_8 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have hExpIdentity_7 : weightedWronskianRatio D S.finsuppStrictBound c ≤ X ^ 2 :=
    le_trans (by unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)) hMaxIdentity_8
  have hdpImpl : (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp algebraMapInProof_156
    rw [hUnfoldIdentity_7, one_mul] at h
    exact h.le.trans hMaxIdentity_8
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := maxBound_156 D S.finsuppStrictBound c hscImpl.ne hscImpl.eq hallImpl
  have hAbsNonnegIdentity := hcomapImpl.trans (max_le hExpIdentity_7 hdpImpl)
  have realInProof_136 := submoduleMatrix_8.trans (max_le hExpIdentity_7 hdpImpl)
  have hPowIdentity_350 := powIdentity_668 c hscImpl.eq mvPolynomialInProof
  have hPb := powIdentity_782 S.finsuppStrictBound c mvPolynomialInProof
  obtain ⟨σ, hσ⟩ := existsEquivPerm_11 c mvPolynomialInProof
  generalize hBEqMatrix : equivPermLam mvPolynomialInProof c = b at hk0Impl hPowIdentity_350 hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, hHballEpsLe, isIntegralAdjoin_72, hEqInProof_66⟩ := epsLe D S.finsuppStrictBound S.δ0 c σ hscImpl.ne hallImpl hjm
  have hY0Impl := maxLeY S.finsuppStrictBound (c ∘ σ) c (maxCoordinateValuation S.finsuppStrictBound c) (maxWronskianRatio D S.finsuppStrictBound c) X hN
    ((hball 0).trans isIntegralAdjoin_72) ((hball 2).trans isIntegralAdjoin_72) hPb hAbsNonnegIdentity realInProof_136
  have hY := hY0Impl
  rw [← isIntegralAdjoin_72, ← hEqInProof_66] at hY
  have hF0 : equivPerm_51 D S.finsuppStrictBound S.δ0 (c ∘ σ) = equivPerm_6 D S.δ0 (c ∘ σ) := by
    unfold equivPerm_51; rw [if_pos (hball 0)]
  have hCardEqBy_7 : S.finsuppStrictBound 2 * X < maxCoordinateValuation S.finsuppStrictBound (c ∘ σ) * S.finsuppStrictBound (equivPerm_6 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← derivativeEqEquivPerm, ← hk0Impl, ← residueEqZero_2]; exact hbig
  have hkeyImpl := equivPermStrictBound_6 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity (c ∘ σ) hb hPowIdentity_350 hball hHballEpsLe X
    hY hCardEqBy_7
  rw [hF0]
  unfold equivPerm_51
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at hCardEqBy_7; exact not_lt_zero' hCardEqBy_7
  · exact hkeyImpl
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, hEps_22, hEps_23, hEps_24, hEps_28⟩ :=
      epsLe D S.finsuppStrictBound S.δ0 c ((Equiv.swap 1 2).trans σ) hscImpl.ne hallImpl hjm
    rw [← equivPermIdentity_25 D S.δ0 (c ∘ σ), hb']
    refine equivPermStrictBound_6 hR K F D S.finsuppStrictBound S.δ0 S.small S.subgroupEquivIdentity _ hb2 ?_ hEps_22 hEps_23 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [hPowIdentity_350, add_comm]
    · rw [hEps_28, hEps_24, ← hb']
      change maxWronskianRatio D S.finsuppStrictBound c ^ 2 * max (S.finsuppStrictBound (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / maxCoordinateValuation S.finsuppStrictBound c ^ 8) (S.finsuppStrictBound 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact hY0Impl
    · rw [hEps_24, ← isIntegralAdjoin_72, ← hb', equivPermIdentity_25]
      exact hCardEqBy_7

theorem linearCombinationMaxEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have h8Impl : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have hvImpl := Valuation.map_sub_eq_of_lt_right v h8Impl
    rw [hd, map_pow] at hvImpl
    rw [max_eq_right (le_of_lt hlt), ← hvImpl] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have h8Impl : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have hvImpl := Valuation.map_sub_eq_of_lt_left v h8Impl
    rw [hd, map_pow] at hvImpl
    rw [max_eq_left (le_of_lt hgt), ← hvImpl] at hs
    exact absurd hs (lt_irrefl _)

theorem maxMaxEqRightLt {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < maxCoordinateValuation v c ∧ v (c 1) < maxCoordinateValuation v c ∧ v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c := by
  have h23 := linearCombinationMaxEq v c heq h
  have h4 : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem equivPermIdentity_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hvImpl : v (c 0) < maxCoordinateValuation v c ∧ v (c 1) < maxCoordinateValuation v c ∧ v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c)
    (hv' : v' (c 0) < maxCoordinateValuation v' c ∧ v' (c 1) < maxCoordinateValuation v' c ∧ v' (c 2) = maxCoordinateValuation v' c ∧ v' (c 3) = maxCoordinateValuation v' c)
    (k : Fin 4) : equivPerm_51 D v' δ (equivPermLam k c) = equivPerm_51 D v δ (equivPermLam k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := hvImpl
  obtain ⟨h0Impl, h1Impl, h2', h3Impl⟩ := hv'
  unfold equivPerm_51
  rw [finCasesMaxCommEq, finCasesMaxCommEq]
  fin_cases k <;>
    simp [equivPermLam, existsFrameFlat, h2, h3, h2', h3Impl, ne_of_lt h0, ne_of_lt h1, ne_of_lt h0Impl, ne_of_lt h1Impl]

theorem equivPermStrictBound_4 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, -⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hpos := valuePos_273 S.finsuppStrictBound c hscImpl.ne
  have hm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : maxCoordinateValuation S.finsuppStrictBound c = max (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) :=
    univEqMax_6
  have hm0 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := maxMaxEqRightLt S.finsuppStrictBound c hscImpl.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have hmdImpl : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact eqOrNeZeroLtIffLt S (by rw [h2]; exact h0) d
    · exact eqOrNeZeroLtIffLt S (by rw [h2]; exact h1) d
  rw [equivPermIdentity_22 D S.finsuppStrictBound (S.w d) S.δ0 c hs0 (maxMaxEqRightLt (S.w d) c hscImpl.eq hmdImpl) mvPolynomialInProof,
    sub_self, map_zero]
  have hn := derivativeEqEquivPerm D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)
  rw [← hk0Impl, ← residueEqZero_2] at hn
  have hp : 0 < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le hbig
  rw [hn] at hp
  refine zero_lt_iff.mpr fun h0Impl => ?_
  rw [h0Impl, mul_zero] at hp
  exact lt_irrefl _ hp

theorem nIdentity_57 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra hNeInProof
  have hlt : v g < N := lt_of_le_of_ne hg hNeInProof
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have h8Impl : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt h8Impl hd))

theorem nIdentityMaxCommEq {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨nIdentity_57 v N g h hmax hd,
    nIdentity_57 v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem unfoldDivEqOneIffEqEq {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : maxCoordinateValuation v x ≠ 0) (h1 : firstPairValuationRatio v x = 1)
    (h2 : firstPairValuationRatio v (existsFrameFlat x) = 1) (hnb : eighthPowerGapRatio v x < 1) : ∀ i, v (x i) = maxCoordinateValuation v x := by
  have hA : maxCoordinateValuation v (existsFrameFlat x) = maxCoordinateValuation v x := finCasesMaxCommEq v x 2
  unfold firstPairValuationRatio at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = maxCoordinateValuation v x := h2
  unfold eighthPowerGapRatio at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have hd2Impl : v (x 2 ^ 8 - x 3 ^ 8) < maxCoordinateValuation v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = eighthPowerDifference x := by unfold eighthPowerDifference; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := nIdentityMaxCommEq v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := nIdentityMaxCommEq v _ _ _ h2' hd2Impl
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem existsEquivPerm_8 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), equivPermLam k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem powBoundInProof_1862 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : maxCoordinateValuation v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : maxScaledMinorRatio D v δ x ≤ maxWronskianRatio D v x) (k : Fin 4) :
    v (scaledDifferentialMinor D δ x k ^ 2 - scaledDifferentialMinor D δ' x k ^ 2) ≤ v 8 * maxWronskianRatio D v x ^ 2 * maxCoordinateValuation v x ^ 6 := by
  have hB := subLePow_5 D v δ δ' φ x hφ k
  have h8Impl : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (scaledDifferentialMinor D δ x k) ≤ maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3 := by
    have h1 : scaledMinorValuationRatio D v δ x k ≤ maxScaledMinorRatio D v δ x := Finset.le_sup (f := scaledMinorValuationRatio D v δ x) (Finset.mem_univ k)
    have h3 : v (scaledDifferentialMinor D δ x k) = scaledMinorValuationRatio D v δ x k * maxCoordinateValuation v x ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (scaledDifferentialMinor D δ' x k - scaledDifferentialMinor D δ x k) ≤ maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' h8Impl)
  have hs : v (scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k) ≤ maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3 := by
    have e : scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k = 2 * scaledDifferentialMinor D δ x k + (scaledDifferentialMinor D δ' x k - scaledDifferentialMinor D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : scaledDifferentialMinor D δ x k ^ 2 - scaledDifferentialMinor D δ' x k ^ 2 =
      (scaledDifferentialMinor D δ x k - scaledDifferentialMinor D δ' x k) * (scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (scaledDifferentialMinor D δ' x k - scaledDifferentialMinor D δ x k) * v (scaledDifferentialMinor D δ x k + scaledDifferentialMinor D δ' x k)
        ≤ (v 8 * (maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3)) * (maxWronskianRatio D v x * maxCoordinateValuation v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * maxWronskianRatio D v x ^ 2 * maxCoordinateValuation v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mulLtE_3 (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem equivPermEqPow_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (equivPerm_6 D δ x - equivPerm_6 D δ' x) = v (scaledDifferentialMinor D δ x 0 ^ 2 - scaledDifferentialMinor D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : equivPerm_6 D δ x - equivPerm_6 D δ' x = (scaledDifferentialMinor D δ x 0 ^ 2 - scaledDifferentialMinor D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold equivPerm_6; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem equivPermEqPow_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (equivPerm_8 D δ x - equivPerm_8 D δ' x) =
      v (scaledDifferentialMinor D δ x 2 ^ 2 - scaledDifferentialMinor D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : equivPerm_8 D δ x - equivPerm_8 D δ' x =
      (scaledDifferentialMinor D δ x 2 ^ 2 - scaledDifferentialMinor D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold equivPerm_8; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem equivPermStrictBound (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hxi, -, -⟩ := hC0Impl hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  set b := equivPermLam mvPolynomialInProof c with hb
  have h2 : S.finsuppStrictBound 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt (valuePos_273 S.finsuppStrictBound c hscImpl.ne)
  have hR := hq
  unfold ToMultisetCondition at hR
  rw [if_neg hem] at hR
  obtain ⟨valuationCondition_95, hnb, -, hjm⟩ := hR
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_259 S.finsuppStrictBound c hscImpl.ne) (not_lt.mp hem)
  have hallImpl := unfoldDivEqOneIffEqEq S.finsuppStrictBound c hscImpl.eq hN hUnfoldIdentity_7 valuationCondition_95 hnb
  have hE : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) := by
    have hAlgebraMapEqEquivPerm : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) := by
      rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq]
    have hX : S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [hUnfoldIdentity_7, one_mul] at algebraMapInProof_156
      refine lt_of_lt_of_le (not_le.mp algebraMapInProof_156) ?_
      rw [← hxi]; exact hB.2.2.1
    have h8Impl : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [h8Impl, ← hAlgebraMapEqEquivPerm]
    refine lt_of_le_of_lt ?_ hbig
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := existsEquivPerm_8 c mvPolynomialInProof
  rw [← hb] at hσ
  obtain ⟨isIntegralAdjoin_72, hEqInProof_66, hHballEpsLe⟩ := univIdentityUnfoldEq D S.finsuppStrictBound S.δ0 c σ
  rw [← hσ] at isIntegralAdjoin_72 hEqInProof_66 hHballEpsLe
  have hball : ∀ i, S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound c := by
    intro i; rw [hσ]; exact hallImpl (σ i)
  have hDetFinThree_6 : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by rw [isIntegralAdjoin_72]; exact hN
  have hEps_20 : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 b ≤ maxWronskianRatio D S.finsuppStrictBound b := by rw [hHballEpsLe, hEqInProof_66]; exact hjm.le
  have hPowIdentity_762 : maxCoordinateValuation S.finsuppStrictBound c ^ 7 / maxCoordinateValuation S.finsuppStrictBound c ^ 14 * maxCoordinateValuation S.finsuppStrictBound c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b) = G at hE ⊢
  unfold equivPerm_51
  split_ifs with hi1 hi2Impl
  · rw [equivPermEqPow_18, hball 0]
    have hsq := powBoundInProof_1862 D S.finsuppStrictBound S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) hDetFinThree_6 h2 hEps_20 0
    rw [hEqInProof_66, isIntegralAdjoin_72] at hsq
    exact mulLtE_3 _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [equivPermEqPow_6, hball 0, hball 2]
    have hsq := powBoundInProof_1862 D S.finsuppStrictBound S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) hDetFinThree_6 h2 hEps_20 2
    rw [hEqInProof_66, isIntegralAdjoin_72] at hsq
    exact mulLtE_3 _ _ _ _ _ hPowIdentity_762 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hxNImpl, hEquivSwap_3, hEquivSwap_2⟩ := univIdentityUnfoldEq D S.finsuppStrictBound S.δ0 b (Equiv.swap 1 2)
    rw [hb', equivPermEqPow_6]
    have hx0 : S.finsuppStrictBound ((b ∘ Equiv.swap 1 2) 0) = maxCoordinateValuation S.finsuppStrictBound c := hball _
    have hx2 : S.finsuppStrictBound ((b ∘ Equiv.swap 1 2) 2) = maxCoordinateValuation S.finsuppStrictBound c := hball _
    rw [hx0, hx2]
    have hsq := powBoundInProof_1862 D S.finsuppStrictBound S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [hxNImpl]; exact hDetFinThree_6) h2 (by rw [hEquivSwap_2, hEquivSwap_3]; exact hEps_20) 2
    rw [hEquivSwap_3, hxNImpl, hEqInProof_66, isIntegralAdjoin_72] at hsq
    exact mulLtE_3 _ _ _ _ _ hPowIdentity_762 hsq hE

theorem subEqMul_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ' c 2 - scaledDifferentialMinor D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * coordinateWronskian D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * coordinateWronskian D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * coordinateWronskian D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem succAboveUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem valuationMapEqOfSubLtEq_2 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have h8Impl := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at h8Impl
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h8Impl

theorem maxMaxSelfEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ maxCoordinateValuation v c = v (c 2) := by
  have e := valuationMapEqOfSubLtEq_2 v c h23
  refine ⟨e, ?_⟩
  have h4 : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem equivPermStrictBound_5 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hk : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 2) :
    S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  have hxi := (hC0Impl hq).1
  have hX2 := hB.2.2.1
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hEquivEqBy : S.finsuppStrictBound 2 ≤ 1 := hSmallIdentity_2.le
  have hNpos : 0 < maxCoordinateValuation S.finsuppStrictBound c := valuePos_273 S.finsuppStrictBound c hscImpl.ne
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := hNpos.ne'
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hMaxEqBy_28 : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := by
    have h := hem
    unfold firstPairValuationRatio at h
    rwa [div_lt_one₀ hNpos] at h
  have h0 : S.finsuppStrictBound (c 0) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt (le_max_left _ _) hMaxEqBy_28
  have h1 : S.finsuppStrictBound (c 1) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt (le_max_right _ _) hMaxEqBy_28
  have h4 : maxCoordinateValuation S.finsuppStrictBound c = max (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) :=
    univEqMax_6
  have hLeTransIdentity_57 : maxCoordinateValuation S.finsuppStrictBound c ≤ max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
    by_contra hcon
    have h5 := max_lt hMaxEqBy_28 (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have hPowIdentity_128 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hscImpl.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have hValuationIdentity_22 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < S.finsuppStrictBound (c 3 ^ 8) := by
    rcases le_max_iff.mp hLeTransIdentity_57 with h | h
    · have e2 : S.finsuppStrictBound (c 2 ^ 8) = maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have e3Impl : S.finsuppStrictBound (c 3 ^ 8) = S.finsuppStrictBound (c 2 ^ 8) := by
        have h6Impl := Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact hPowIdentity_128)
        rwa [sub_sub_cancel] at h6Impl
      rw [e3Impl, e2]
      exact hPowIdentity_128
    · rw [map_pow, le_antisymm (hle 3) h]
      exact hPowIdentity_128
  have epsInProof_12 := valuationMapEqOfSubLtEq_2 S.finsuppStrictBound c hValuationIdentity_22
  have hc2Impl : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c := by
    rw [← epsInProof_12, max_self] at hLeTransIdentity_57
    exact le_antisymm (hle 2) hLeTransIdentity_57
  have h0Impl : S.finsuppStrictBound (c 0) < S.finsuppStrictBound (c 2) := by rw [hc2Impl]; exact h0
  have h1Impl : S.finsuppStrictBound (c 1) < S.finsuppStrictBound (c 2) := by rw [hc2Impl]; exact h1
  obtain ⟨-, hd2Impl⟩ := maxMaxSelfEq (S.w d) c (eqOrNeZeroLtIffLt S h0Impl d) (eqOrNeZeroLtIffLt S h1Impl d) (eqOrNeZeroLtIffLt S hValuationIdentity_22 d)
  have hd0Impl : S.w d (c 0) ≠ maxCoordinateValuation (S.w d) c := by rw [hd2Impl]; exact (eqOrNeZeroLtIffLt S h0Impl d).ne
  have hR := hq
  unfold ToMultisetCondition at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have hM0Impl : S.finsuppStrictBound (c 0) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ inlInr]; exact le_max_left _ _
  have hM1 : S.finsuppStrictBound (c 1) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ inlInr]; exact le_max_right _ _
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := fun i j => by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hPowBound_94 : S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    unfold firstWronskianRatio at hpn
    rw [← div_mul_cancel₀ (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (pow_ne_zero 2 inlInr)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio at hmn
    rw [← div_mul_cancel₀ (S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2)) (pow_ne_zero 3 inlInr)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    exact_mod_cast hφ g
  have h3 : maxCoordinateValuation S.finsuppStrictBound c ^ 3 = maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := pow_succ' _ 2
  have hPowEqBy_30 : ∀ i j k, S.finsuppStrictBound (c i) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c →
      S.finsuppStrictBound ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤
        S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c)) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (hplImpl j k)
      _ = _ := by rw [h3]; ac_rfl
  have t3Impl : S.finsuppStrictBound ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * coordinateWronskian D c 0 1) ≤
      S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound c) * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) hPowBound_94
      _ = _ := by rw [h3]; ac_rfl
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have h4Impl : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hLeTransIdentity_97 : S.finsuppStrictBound 8 ≤ 1 := by
    rw [h8Impl, h4Impl]
    exact mul_le_one' (mul_le_one' hEquivEqBy hEquivEqBy) hEquivEqBy
  have hdm : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤
      S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    rw [subEqMul_9 D S.δ0 (S.δ d) φ c, map_mul, h8Impl, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hPowEqBy_30 0 1 3 hM0Impl) (hPowEqBy_30 1 0 3 hM1)) t3Impl
  have hm' : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    have e : scaledDifferentialMinor D (S.δ d) c 2 = scaledDifferentialMinor D S.δ0 c 2 + (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' hLeTransIdentity_97))
  have hsq : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) ≤
      S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) *
        (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    have e : scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2 =
        -(scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) * (scaledDifferentialMinor D S.δ0 c 2 + scaledDifferentialMinor D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have hform : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) := by
    rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq]
  have hXE : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp algebraMapInProof_156) ?_)
    rw [← hxi]
    exact hX2
  have hAlgebraMapEqBy_72 : S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ hbig
    rw [h8Impl, h4Impl, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' hEquivEqBy) hXE.le
  have polynomialPadicAlgCl_2 : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) := by
    rw [map_div₀, map_pow, hc2Impl, div_lt_iff₀ (pow_pos hNpos 7)]
    have h6Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 6 = maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := pow_add _ 3 3
    have h7 : maxCoordinateValuation S.finsuppStrictBound c ^ 7 = maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.finsuppStrictBound 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := by rw [h6Impl, sq]; ac_rfl
      _ < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) * maxCoordinateValuation S.finsuppStrictBound c ^ 6 :=
          mul_lt_mul_of_pos_right hAlgebraMapEqBy_72 (pow_pos hNpos 6)
      _ = _ := by rw [hform, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have hMatrixIdentity_3 : equivPermLam 0 c = c := rfl
    rw [hMatrixIdentity_3] at polynomialPadicAlgCl_2 ⊢
    have hAevalNeRightNeZeroOfMul : S.w d (c 2) = maxCoordinateValuation (S.w d) c := hd2Impl.symm
    have f1 : ∀ δ, equivPerm_51 D (S.w d) δ c = equivPerm_8 D δ c := fun δ => by
      unfold equivPerm_51
      rw [if_neg hd0Impl, if_pos hAevalNeRightNeZeroOfMul]
    rw [f1, f1]
    have e : equivPerm_8 D S.δ0 c - equivPerm_8 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have hC2NeNonZeroDivisors : c 2 ≠ 0 := hscImpl.ne 2
      unfold equivPerm_8
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) polynomialPadicAlgCl_2
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le h0Impl)]
    exact h0Impl.le
  ·
    have hk2Impl : equivPermLam 2 c = existsFrameFlat c := rfl
    rw [hk2Impl] at polynomialPadicAlgCl_2 ⊢
    have hdA : S.w d (existsFrameFlat c 0) = maxCoordinateValuation (S.w d) (existsFrameFlat c) := by
      have hA : maxCoordinateValuation (S.w d) (existsFrameFlat c) = maxCoordinateValuation (S.w d) c := finCasesMaxCommEq (S.w d) c 2
      rw [hA]
      exact hd2Impl.symm
    have f1 : ∀ δ, equivPerm_51 D (S.w d) δ (existsFrameFlat c) = equivPerm_6 D δ (existsFrameFlat c) := fun δ => by
      unfold equivPerm_51
      rw [if_pos hdA]
    rw [f1, f1]
    have e : equivPerm_6 D S.δ0 (existsFrameFlat c) - equivPerm_6 D (S.δ d) (existsFrameFlat c) =
        (scaledDifferentialMinor D S.δ0 c 2 ^ 2 - scaledDifferentialMinor D (S.δ d) c 2 ^ 2) / existsFrameFlat c 0 ^ 7 := by
      unfold equivPerm_6
      rw [succAboveUnfoldEq, succAboveUnfoldEq]
      ring
    rw [e]
    exact polynomialPadicAlgCl_2

theorem mulStrictBound_18 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem powStrictBound_155 {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have integralClosureAdjoin : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ integralClosureAdjoin]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ integralClosureAdjoin, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have e3Impl := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) e3Impl)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z hZImpl
    have h3 : M * v B < Y * N * v B := mulStrictBound_18 hY integralClosureAdjoin
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := hZImpl
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := mulStrictBound_18 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have h6Impl : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have h8Impl := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd h6Impl (not_le.mpr h8Impl)

theorem powStrictBound_113 {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := powStrictBound_155 v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem addIdentity_1113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 c) 2 =
        4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) ∧
      scaledDifferentialMinor D δ (equivPermLam 3 c) 0 =
        4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) := by
  constructor <;>
  · unfold scaledDifferentialMinor deletedCoordinateMinor
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [equivPermLam, existsFrameFlat, Fin.succAbove, coordinateWronskian, Fin.lt_def]
    left; ring

theorem addLePow_142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (coordinateWronskian D c 1 2) ≤ T) (h1 : v (c 1) * v (coordinateWronskian D c 0 2) ≤ T)
    (h2 : v (c 2) * v (coordinateWronskian D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) -
      4 * (δ' (c 1) * coordinateWronskian D c 0 2 - δ' (c 0) * coordinateWronskian D c 1 2 + δ' (c 2) * coordinateWronskian D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have hidImpl : 4 * (δ (c 1) * coordinateWronskian D c 0 2 - δ (c 0) * coordinateWronskian D c 1 2 + δ (c 2) * coordinateWronskian D c 1 0) -
      4 * (δ' (c 1) * coordinateWronskian D c 0 2 - δ' (c 0) * coordinateWronskian D c 1 2 + δ' (c 2) * coordinateWronskian D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * coordinateWronskian D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * coordinateWronskian D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * coordinateWronskian D c 1 0) := by
    simp only [coordinateWronskian]; ring
  have hPowEqAlgebraMap : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (coordinateWronskian D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (coordinateWronskian D c j k)
        ≤ v 2 * v (c i) * v (coordinateWronskian D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (coordinateWronskian D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [hidImpl, map_mul, hPowEqAlgebraMap]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem maxUnfoldEq {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < maxCoordinateValuation u c)
    (h1 : u (c 1) < maxCoordinateValuation u c) : u (c 2) = maxCoordinateValuation u c ∧ u (c 3) = maxCoordinateValuation u c := by
  have hN : maxCoordinateValuation u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold maxCoordinateValuation; exact univEqMax_6
  have h23 : max (u (c 2)) (u (c 3)) = maxCoordinateValuation u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have hsmImpl : u (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have hEps_15 : u (c 2) = u (c 3) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at hsmImpl; exact lt_irrefl _ hsmImpl
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at hsmImpl; exact lt_irrefl _ hsmImpl
  rw [← hEps_15, max_self] at h23
  exact ⟨h23, hEps_15 ▸ h23⟩

theorem powBoundInProof_1445 (w2Impl em maxWronskianRatio N c1 t P : Γ) (hw : w2Impl ≤ 1) (hc1 : c1 ≤ em * N)
    (hC1LeN : c1 ≤ N) (ht : t ≤ w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) (hP : P ≤ maxWronskianRatio * (em * maxWronskianRatio) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have hOneBound_37 : w2Impl ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have hw2Impl : w2Impl ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 * N := by gcongr
      _ = w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 14 * w2Impl ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have hc7 : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 *
          (maxWronskianRatio * (em * maxWronskianRatio) * N ^ 13) * N ^ 2 := by gcongr
      _ = (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * w2Impl ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem powBoundInProof_1453 (w2Impl em maxWronskianRatio N t P : Γ) (hw : w2Impl ≤ 1)
    (ht : t ≤ w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) (hP : P ≤ (em * maxWronskianRatio) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have hOneBound_37 : w2Impl ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have hw2Impl : w2Impl ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 * N := by gcongr
      _ = w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 7 * w2Impl ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (w2Impl ^ 3 * (em * maxWronskianRatio * N ^ 3)) ^ 2 * ((em * maxWronskianRatio) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * w2Impl ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (w2Impl * (w2Impl * (em * maxWronskianRatio) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem equivPermStrictBound_7 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (mvPolynomialInProof : Fin 4) (hk0Impl : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) =
      derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) (d : S.Dir)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hk : mvPolynomialInProof = 1 ∨ mvPolynomialInProof = 3) :
    S.finsuppStrictBound (equivPerm_51 D (S.w d) S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q)) - equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof (subMemSubmodule a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hscImpl, hC0Impl⟩ := hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q
  obtain ⟨hEps_27, -, -⟩ := hC0Impl hq
  set c := subMemSubmodule a (algebraMap K F z) q with hc
  have hNeInProof := hscImpl.ne
  have hN : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := (valuePos_273 S.finsuppStrictBound c hNeInProof).ne'
  have hw2Impl : S.finsuppStrictBound 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have hMulEqMax : firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c = max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) := by
    unfold firstPairValuationRatio; exact div_mul_cancel₀ _ hN
  have hc0 : S.finsuppStrictBound (c 0) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by rw [hMulEqMax]; exact le_max_left _ _
  have hc1 : S.finsuppStrictBound (c 1) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by rw [hMulEqMax]; exact le_max_right _ _
  have hMulEqBy_252 : firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c < maxCoordinateValuation S.finsuppStrictBound c := by
    simpa using mulStrictBound_18 hem hN
  have hlt0 : S.finsuppStrictBound (c 0) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt hc0 hMulEqBy_252
  have hlt1 : S.finsuppStrictBound (c 1) < maxCoordinateValuation S.finsuppStrictBound c := lt_of_le_of_lt hc1 hMulEqBy_252
  have cardInProof_126 : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have hunitInProof_6 := hq
  unfold ToMultisetCondition at hunitInProof_6
  rw [if_pos hem] at hunitInProof_6
  have hPowEqBy_703 : S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    have h := hunitInProof_6.1.le
    unfold firstWronskianRatio at h
    have e : coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
    rw [e, Valuation.map_neg]
    calc S.finsuppStrictBound (coordinateWronskian D c 0 1) = S.finsuppStrictBound (coordinateWronskian D c 0 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have hTopEqPosOfNeZero := maxUnfoldEq S.finsuppStrictBound c hscImpl.eq hlt0 hlt1
  have hByIdentity_116 : ∀ i, S.finsuppStrictBound (c i) < maxCoordinateValuation S.finsuppStrictBound c → S.w d (c i) < maxCoordinateValuation (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := monotoneInProof_56 (not_lt.mp h')
    rw [monotoneIdentity_6, monotoneIdentity_5, monotoneIdentity_12] at h2
    exact absurd h (not_lt.mpr h2)
  have htopd := maxUnfoldEq (S.w d) c hscImpl.eq (hByIdentity_116 0 hlt0) (hByIdentity_116 1 hlt1)
  have hbrImpl : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < maxCoordinateValuation u c → u (c 3) = maxCoordinateValuation u c →
      equivPerm_51 D u δ (equivPermLam 1 c) = equivPerm_8 D δ (equivPermLam 1 c) ∧
        equivPerm_51 D u δ (equivPermLam 3 c) = equivPerm_6 D δ (equivPermLam 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold equivPerm_51
      rw [if_neg (by rw [finCasesMaxCommEq, show equivPermLam 1 c 0 = c 1 by simp [equivPermLam]]; exact h1.ne),
        if_pos (by rw [finCasesMaxCommEq, show equivPermLam 1 c 2 = c 3 by simp [equivPermLam]]; exact h3)]
    · unfold equivPerm_51
      rw [if_pos (by rw [finCasesMaxCommEq, show equivPermLam 3 c 0 = c 3 by simp [equivPermLam]]; exact h3)]
  have hColIdentityNonneg := fun δ => hbrImpl S.finsuppStrictBound δ hlt1 hTopEqPosOfNeZero.2
  have hHtopdIdentity := fun δ => hbrImpl (S.w d) δ (hByIdentity_116 1 hlt1) htopd.2
  have hY : S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) <
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) * maxCoordinateValuation S.finsuppStrictBound c := by
    have h1 := derivativeEqEquivPerm D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)
    rw [finCasesMaxCommEq] at h1
    rw [mul_comm (S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c))), ← h1, ← hk0Impl, ← residueEqZero_2]
    refine lt_of_le_of_lt ?_ hbig
    gcongr
    by_contra hX
    apply algebraMapInProof_156
    rw [← hEps_27]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have homogeneousComponentMemMove := addLePow_142 D S.finsuppStrictBound S.δ0 (S.δ d) φ c
    (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) hφ'
    (by calc S.finsuppStrictBound (c 0) * S.finsuppStrictBound (coordinateWronskian D c 1 2)
          ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr; exact hplImpl 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 0 2)
          ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr; exact hplImpl 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
          ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr; exact cardInProof_126 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(hColIdentityNonneg S.δ0).1] at hY ⊢
    rw [(hHtopdIdentity S.δ0).1, (hHtopdIdentity (S.δ d)).1]
    unfold equivPerm_8 at hY ⊢
    have hb0Impl : equivPermLam 1 c 0 = c 1 := by simp [equivPermLam]
    have hb2 : equivPermLam 1 c 2 = c 3 := by simp [equivPermLam]
    have hB0 : equivPermLam 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact hNeInProof 3)
    have hP : S.finsuppStrictBound (coordinateWronskian D (equivPermLam 1 c) 1 3 * (equivPermLam 1 c 2 ^ 8 * equivPermLam 1 c 3 * coordinateWronskian D (equivPermLam 1 c) 0 1 +
        eighthPowerDifference (equivPermLam 1 c) * equivPermLam 1 c 0 * coordinateWronskian D (equivPermLam 1 c) 1 3)) ≤
        maxWronskianRatio D S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 13 := by
      have e : coordinateWronskian D (equivPermLam 1 c) 1 3 * (equivPermLam 1 c 2 ^ 8 * equivPermLam 1 c 3 * coordinateWronskian D (equivPermLam 1 c) 0 1 +
          eighthPowerDifference (equivPermLam 1 c) * equivPermLam 1 c 0 * coordinateWronskian D (equivPermLam 1 c) 1 3) =
          coordinateWronskian D c 0 2 * (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * coordinateWronskian D c 0 2) := by
        simp [equivPermLam, coordinateWronskian, eighthPowerDifference]
      rw [e, map_mul]
      have hbe : S.finsuppStrictBound (c 1 ^ 8 - c 0 ^ 8) ≤ maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (cardInProof_126 _) 8
      have hs : S.finsuppStrictBound (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * coordinateWronskian D c 0 2) ≤
          firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.finsuppStrictBound (c 3) ^ 8 * S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
              ≤ maxCoordinateValuation S.finsuppStrictBound c ^ 8 * maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
                gcongr
                · exact cardInProof_126 3
                · exact cardInProof_126 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.finsuppStrictBound (c 1 ^ 8 - c 0 ^ 8) * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 0 2)
              ≤ maxCoordinateValuation S.finsuppStrictBound c ^ 8 * (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
                gcongr
                exact hplImpl 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.finsuppStrictBound (coordinateWronskian D c 0 2) *
            S.finsuppStrictBound (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * coordinateWronskian D c 0 2)
          ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 11) := by
            gcongr
            exact hplImpl 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (addIdentity_1113 D S.δ0 c).1
    have hmdImpl := (addIdentity_1113 D (S.δ d) c).1
    have ht : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 c) 2 - scaledDifferentialMinor D (S.δ d) (equivPermLam 1 c) 2) ≤
        S.finsuppStrictBound 2 ^ 3 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
      rw [hm, hmdImpl]; exact homogeneousComponentMemMove
    obtain ⟨i1Impl, i2Impl⟩ := powBoundInProof_1445 (S.finsuppStrictBound 2) (firstPairValuationRatio S.finsuppStrictBound c) (maxWronskianRatio D S.finsuppStrictBound c) (maxCoordinateValuation S.finsuppStrictBound c)
      (S.finsuppStrictBound (c 1)) _ _ hw2Impl hc1 (cardInProof_126 1) ht hP
    refine powStrictBound_155 S.finsuppStrictBound _ _ _ _ _ (maxCoordinateValuation S.finsuppStrictBound c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, hb0Impl, hb2, hTopEqPosOfNeZero.2]; exact i1Impl
    · rw [map_pow, map_pow, hb0Impl, hb2, hTopEqPosOfNeZero.2]; exact i2Impl
  ·
    rw [(hColIdentityNonneg S.δ0).2] at hY ⊢
    rw [(hHtopdIdentity S.δ0).2, (hHtopdIdentity (S.δ d)).2]
    unfold equivPerm_6 at hY ⊢
    have hb0Impl : equivPermLam 3 c 0 = c 3 := by simp [equivPermLam]
    have hB0 : equivPermLam 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [hb0Impl]; exact hNeInProof 3)
    have hP : S.finsuppStrictBound (equivPermLam 3 c 1 * equivPermLam 3 c 2 * coordinateWronskian D (equivPermLam 3 c) 1 3 * coordinateWronskian D (equivPermLam 3 c) 2 3) ≤
        (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := by
      have e : equivPermLam 3 c 1 * equivPermLam 3 c 2 * coordinateWronskian D (equivPermLam 3 c) 1 3 * coordinateWronskian D (equivPermLam 3 c) 2 3 =
          c 2 * c 1 * coordinateWronskian D c 2 0 * coordinateWronskian D c 1 0 := by
        simp [equivPermLam, coordinateWronskian]
      rw [e, map_mul, map_mul, map_mul]
      calc S.finsuppStrictBound (c 2) * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
          ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) *
            (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
            gcongr
            · exact cardInProof_126 2
            · exact hplImpl 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (addIdentity_1113 D S.δ0 c).2
    have hmdImpl := (addIdentity_1113 D (S.δ d) c).2
    have ht : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 3 c) 0 - scaledDifferentialMinor D (S.δ d) (equivPermLam 3 c) 0) ≤
        S.finsuppStrictBound 2 ^ 3 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
      rw [hm, hmdImpl]; exact homogeneousComponentMemMove
    obtain ⟨i1Impl, i2Impl⟩ := powBoundInProof_1453 (S.finsuppStrictBound 2) (firstPairValuationRatio S.finsuppStrictBound c) (maxWronskianRatio D S.finsuppStrictBound c) (maxCoordinateValuation S.finsuppStrictBound c)
      _ _ hw2Impl ht hP
    refine powStrictBound_113 S.finsuppStrictBound _ _ _ _ (maxCoordinateValuation S.finsuppStrictBound c) _ hB0 hY ?_ ?_
    · rw [map_pow, hb0Impl, hTopEqPosOfNeZero.2]; exact i1Impl
    · rw [map_pow, hb0Impl, hTopEqPosOfNeZero.2]; exact i2Impl

end OfLexInjMaxMulMulLeftTheory_2

theorem powEqAlgebraMap_8 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : ¬ maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  exact powEqAlgebraMap_12 hC hT K F D S a z X hz hs q hq algebraMapInProof_156 residueEqZero_2 fun mvPolynomialInProof hk0Impl d => by
    by_cases hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
    · refine equivPermStrictBound_8 S _ d (OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_4 hR hC hT K F D S a z X hz
        hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2 mvPolynomialInProof hk0Impl d hem) ?_
      by_cases hk : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 2
      · exact OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_5 hR hC hT K F D S a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2
          mvPolynomialInProof hk0Impl d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_7 hR hC hT K F D S a z X hz hs hB            hbig hmax q hq algebraMapInProof_156 residueEqZero_2
          mvPolynomialInProof hk0Impl d hem (key mvPolynomialInProof hk)
    · exact equivPermStrictBound_8 S _ d (OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound_9 hR hC hT K F D S a z X hz
        hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2 mvPolynomialInProof hk0Impl d hem) (OfLexInjMaxMulMulLeftTheory_2.equivPermStrictBound hR hC hT K F D S
        a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2 mvPolynomialInProof hk0Impl d hem)

def epsInProof_2 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def epsInProof_9 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem mulIdentity_884 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : subMemSubmodule a ζ q i = epsInProof_9 ζ q i * a (epsInProof_2 q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_9, epsInProof_2]

theorem mulIdentityMapMulEq_2 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (subMemSubmodule a ζ q i) = v (a (epsInProof_2 q i)) := by
  rw [mulIdentity_884, map_mul]; unfold epsInProof_9; split_ifs <;> simp [hζ]

theorem mulIdentity_1531 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    coordinateWronskian D (subMemSubmodule a ζ q) i j = epsInProof_9 ζ q i * epsInProof_9 ζ q j *
        coordinateWronskian D a (epsInProof_2 q i) (epsInProof_2 q j) := by
  have hu : ∀ k, D (epsInProof_9 ζ q k) = 0 := by
    intro k; unfold epsInProof_9; split_ifs
    · exact hD
    · simp
  simp only [coordinateWronskian, mulIdentity_884, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem mulIdentityMapMulEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (hvImpl : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (coordinateWronskian D (subMemSubmodule a ζ q) i j) =
      v (coordinateWronskian D a (epsInProof_2 q i) (epsInProof_2 q j)) := by
  rw [mulIdentity_1531 D a ζ hD, map_mul, map_mul]; unfold epsInProof_9; split_ifs <;> simp [hvImpl]

theorem qIdentity_34 (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (epsInProof_2 q 0) < N) (h1 : f (epsInProof_2 q 1) < N)
    (e0 : f (epsInProof_2 q' 0) = N) (e1 : f (epsInProof_2 q' 1) = N)
    (epsInProof_12 : f (epsInProof_2 q' 2) = N ∨ f (epsInProof_2 q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [epsInProof_2] at h0 h1 e0 e1 epsInProof_12 ⊢ <;> rcases epsInProof_12 with e | e <;> simp_all

theorem maxLeTotalEq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < maxCoordinateValuation v c) :
    v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c := by
  have hs : maxCoordinateValuation v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := univEqMax_6
  have h23 : max (v (c 2)) (v (c 3)) = maxCoordinateValuation v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < maxCoordinateValuation v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = maxCoordinateValuation v c := by rw [← h23, max_eq_right h.le]
    have h8Impl : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h8Impl, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = maxCoordinateValuation v c := by rw [← h23, max_eq_left h.le]
    have h8Impl : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem valuePos_280 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < maxCoordinateValuation v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem maxBound_194 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ maxCoordinateValuation v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem maxIff_2 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < maxCoordinateValuation v c) : firstPairValuationRatio v c < 1 ↔ max (v (c 0)) (v (c 1)) < maxCoordinateValuation v c := by
  unfold firstPairValuationRatio; rw [div_lt_iff₀ hc, one_mul]

theorem qIdentity_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (q q' : Fin 3 × Bool) (hq : firstPairValuationRatio v (subMemSubmodule a ζ q) < 1) (hr : ToMultisetCondition D v δ (subMemSubmodule a ζ q')) :
    q' = q := by
  have hvImpl : v ζ = 1 := oneIdentity_198 v hz
  have hN : ∀ q, maxCoordinateValuation v (subMemSubmodule a ζ q) = maxCoordinateValuation v a := oneIdentityMaxIdentityEq v a hvImpl
  have hpos : 0 < maxCoordinateValuation v a := valuePos_280 v a (hs.ne 0)
  unfold ToMultisetCondition at hr
  split_ifs at hr with h
  · exact qIdentity_44 D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have hq2Impl := (maxIff_2 v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at hq2Impl
    set c := subMemSubmodule a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = maxCoordinateValuation v a := by
      rw [maxIff_2 v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact maxBound_194 v c) (not_lt.mp h)
    have h01Impl : v (c 0) = v (c 1) := by
      by_contra hNeInProof
      unfold eighthPowerGapRatio at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne hNeInProof with hl | hl
      · have h8Impl : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_right v h8Impl, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have h8Impl : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_left v h8Impl, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have hNa : maxCoordinateValuation v (existsFrameFlat c) = maxCoordinateValuation v c := by simpa [equivPermLam] using finCasesMaxCommEq v c 2
    have heImpl : max (v (c 2)) (v (c 3)) = maxCoordinateValuation v a := by
      unfold firstPairValuationRatio at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [hNa, hN]; exact hpos)), hNa, hN] at he
      simpa [existsFrameFlat] using he
    have e0 : v (c 0) = maxCoordinateValuation v a := by rw [← hm, ← h01Impl, max_self]
    have e1 : v (c 1) = maxCoordinateValuation v a := by rw [← h01Impl]; exact e0
    refine qIdentity_34 (fun i => v (a i)) (maxCoordinateValuation v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact lt_of_le_of_lt (le_max_left _ _) hq2Impl
    · show v (a _) < _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact lt_of_le_of_lt (le_max_right _ _) hq2Impl
    · show v (a _) = _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact e0
    · show v (a _) = _
      rw [← mulIdentityMapMulEq_2 v a hvImpl]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← mulIdentityMapMulEq_2 v a hvImpl, ← mulIdentityMapMulEq_2 v a hvImpl]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact heImpl
      · right; rw [← h']; exact heImpl

theorem ltOfLtOfLeZeroLtIffLe_5 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem mulEqAdd_140 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem addIdentity_784 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : deletedCoordinateMinor D b f 0 = f 1 * coordinateWronskian D b 2 3 - f 2 * coordinateWronskian D b 1 3 + f 3 * coordinateWronskian D b 1 2 := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]; ring

theorem addIdentity_1083 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : deletedCoordinateMinor D b f 2 = f 0 * coordinateWronskian D b 1 3 - f 1 * coordinateWronskian D b 0 3 + f 3 * coordinateWronskian D b 0 1 := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove]; ring

theorem subEqMul_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : scaledDifferentialMinor D δ' b 0 - scaledDifferentialMinor D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * coordinateWronskian D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * coordinateWronskian D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * coordinateWronskian D b 1 2) := by
  simp only [scaledDifferentialMinor, addIdentity_784, Function.comp]; unfold coordinateWronskian; ring

theorem subEqMul_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : scaledDifferentialMinor D δ' b 2 - scaledDifferentialMinor D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * coordinateWronskian D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * coordinateWronskian D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * coordinateWronskian D b 0 1) := by
  simp only [scaledDifferentialMinor, addIdentity_1083, Function.comp]; unfold coordinateWronskian; ring

theorem addLeMul_42 {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem mulBoundInProof_325 {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem powStrictBound_106 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have hpmImpl : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have memComplSingletonIff_2 : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right hpmImpl _) _
      _ < _ := memComplSingletonIff_2

def epsInProof_10 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem finCasesEq_26 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    equivPermLam k c i = c (epsInProof_10 k i) := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat, epsInProof_10]

theorem epsIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    coordinateWronskian D (equivPermLam k c) i j = coordinateWronskian D c (epsInProof_10 k i) (epsInProof_10 k j) := by
  simp only [coordinateWronskian, finCasesEq_26]

theorem equivPermStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (coeffInProof_53 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (coordinateWronskian D b i j) ≤ T) (hP : N * v (coordinateWronskian D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (coordinateWronskian D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (equivPerm_8 D δ b) * N) : v (equivPerm_8 D δ' b - equivPerm_8 D δ b) < v (equivPerm_8 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have hPowEqAlgebraMap : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := scaledDifferentialMinor D δ b 2
  set m' := scaledDifferentialMinor D δ' b 2
  set R := coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)
  have e : equivPerm_8 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : equivPerm_8 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : equivPerm_8 D δ' b - equivPerm_8 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have hPowEqMapPow_5 : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (equivPerm_8 D δ b) * N ^ 14 := by
    rw [e, map_div₀, hPowEqMapPow_5, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [subEqMul_14]
    apply addLeMul_42
    · exact mulBoundInProof_325 v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact mulBoundInProof_325 v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact mulBoundInProof_325 v _ _ _ _ (hc 3) (by rw [coeffInProof_53]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (equivPerm_8 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (equivPerm_8 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, hPowEqAlgebraMap]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1) +
        coordinateWronskian D b 1 3 * (eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, coeffInProof_53]
      calc v (coordinateWronskian D b 1 3) * (N ^ 8 * N * v (coordinateWronskian D b 0 1))
          = N ^ 9 * (v (coordinateWronskian D b 0 1) * v (coordinateWronskian D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (eighthPowerDifference b) ≤ s ^ 8 := by
        unfold eighthPowerDifference
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (coordinateWronskian D b 1 3) * (v (eighthPowerDifference b) * v (b 0) * v (coordinateWronskian D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := powStrictBound_106 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, hPowEqMapPow_5, e, map_div₀, hPowEqMapPow_5]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem equivPermStrictBound_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (hb0Impl : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (coordinateWronskian D b i j) ≤ T) (hP : N * v (coordinateWronskian D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (coordinateWronskian D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (equivPerm_6 D δ b) * N) : v (equivPerm_6 D δ' b - equivPerm_6 D δ b) < v (equivPerm_6 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have hPowEqAlgebraMap : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := scaledDifferentialMinor D δ b 0
  set m' := scaledDifferentialMinor D δ' b 0
  set R := b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3
  have e : equivPerm_6 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : equivPerm_6 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : equivPerm_6 D δ' b - equivPerm_6 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have extInProof_21 : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, hb0Impl]
  have hG : v (1 * m ^ 2 + R) = v (equivPerm_6 D δ b) * N ^ 7 := by
    rw [e, map_div₀, extInProof_21, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [subEqMul_10]
    apply addLeMul_42
    · exact mulBoundInProof_325 v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact mulBoundInProof_325 v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact mulBoundInProof_325 v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (equivPerm_6 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (equivPerm_6 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, hPowEqAlgebraMap]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (coordinateWronskian D b 1 3) * v (coordinateWronskian D b 2 3)
          = N * v (b 2) * (v (coordinateWronskian D b 2 3) * v (coordinateWronskian D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (coordinateWronskian D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := powStrictBound_106 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, extInProof_21, e, map_div₀, extInProof_21]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem equivPermIdentity_52 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < maxCoordinateValuation v b)
    (h2 : v (b 2) = maxCoordinateValuation v b) : equivPerm_51 D v δ b = equivPerm_8 D δ b := by
  unfold equivPerm_51; rw [if_neg h0.ne, if_pos h2]

theorem equivPermIdentity_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = maxCoordinateValuation v b) :
    equivPerm_51 D v δ b = equivPerm_6 D δ b := by
  unfold equivPerm_51; rw [if_pos h0]

theorem powIdentity_652 (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem powEqAlgebraMap_23 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' hAlgebraMapEqMapPow_3 hD hB hbig hmax hno hq residueEqZero_2 ⊢
  have hvImpl : ∀ v : Valuation F Γ, v ζ = 1 := fun v => oneIdentity_198 v hAlgebraMapEqMapPow_3
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := (hC K F D S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hAlgebraMapEqMapPow_3 hs q).1
  have hN : ∀ v : Valuation F Γ, maxCoordinateValuation v (subMemSubmodule a ζ q) = maxCoordinateValuation v a := fun v => oneIdentityMaxIdentityEq v a (hvImpl v) q
  have integerInProof_15 : ∀ (v : Valuation F Γ) k, maxCoordinateValuation v (equivPermLam k (subMemSubmodule a ζ q)) = maxCoordinateValuation v a :=
    fun v k => by rw [finCasesMaxCommEq, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < maxCoordinateValuation v a := fun v => valuePos_280 v a (hs.ne 0)
  have hsmImpl : ∀ v : Valuation F Γ, firstPairValuationRatio v (subMemSubmodule a ζ q) < 1 →
      max (v (subMemSubmodule a ζ q 0)) (v (subMemSubmodule a ζ q 1)) < maxCoordinateValuation v a ∧ v (subMemSubmodule a ζ q 2) = maxCoordinateValuation v a ∧
        v (subMemSubmodule a ζ q 3) = maxCoordinateValuation v a := by
    intro v h
    have h1 := (maxIff_2 v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, e3Impl⟩ := maxLeTotalEq v _ hscImpl.eq (by rw [hN]; exact h1)
    rw [hN] at e2 e3Impl
    exact ⟨h1, e2, e3Impl⟩
  obtain ⟨hm0, hLtOfLeOfLtIdentity_7, hEps_31⟩ := hsmImpl S.finsuppStrictBound hq
  have hNatDegreeStrictBound : ∀ d, firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) < 1 := by
    intro d
    rw [maxIff_2 _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (subMemSubmodule a ζ q 2) ≤ maxCoordinateValuation (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (subMemSubmodule a ζ q i)) (Finset.mem_univ 2)
    have analyticAtInProof : S.finsuppStrictBound (subMemSubmodule a ζ q 0) < S.finsuppStrictBound (subMemSubmodule a ζ q 2) := by
      rw [hLtOfLeOfLtIdentity_7]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.finsuppStrictBound (subMemSubmodule a ζ q 1) < S.finsuppStrictBound (subMemSubmodule a ζ q 2) := by
      rw [hLtOfLeOfLtIdentity_7]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((eqOrNeZeroLtIffLt S analyticAtInProof d).trans_le u) ((eqOrNeZeroLtIffLt S l1 d).trans_le u)
  set c := subMemSubmodule a ζ q with hCEqAdd
  set N := maxCoordinateValuation S.finsuppStrictBound a with hXIdentity_2
  set s := max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) with hsdef
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2) with hTdef
  set EvalPderivCondition := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a p.1 p.2) with univSup_28
  have hNLeP : 0 < N := hpos S.finsuppStrictBound
  have hsN : s ≤ N := hm0.le
  have isPreconnectedInProof_12 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c p.1 p.2)) (Finset.mem_univ (i, j))
  have hSupLeIdentity_2 : T ≤ EvalPderivCondition := Finset.sup_le fun p _ => by
    show S.finsuppStrictBound (coordinateWronskian D c p.1 p.2) ≤ EvalPderivCondition
    rw [hCEqAdd, mulIdentityMapMulEq_4 D S.finsuppStrictBound a ζ hD (hvImpl _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a p.1 p.2))
      (Finset.mem_univ (epsInProof_2 q p.1, epsInProof_2 q p.2))
  have hP : N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ s * T := by
    have hidImpl : c 2 * coordinateWronskian D c 0 1 = c 0 * coordinateWronskian D c 2 1 - c 1 * coordinateWronskian D c 2 0 := by unfold coordinateWronskian; ring
    have h := congrArg S.finsuppStrictBound hidImpl
    rw [map_mul, hLtOfLeOfLtIdentity_7] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (isPreconnectedInProof_12 2 1)
    · exact mul_le_mul' (le_max_right _ _) (isPreconnectedInProof_12 2 0)
  have hPowEqOneLePow_13 : S.finsuppStrictBound (coordinateWronskian D c 1 0) = S.finsuppStrictBound (coordinateWronskian D c 0 1) := by
    rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hex : ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a ζ =
      max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2) ^ 2 := by
    rw [xi2, dif_neg hno, dif_pos hex, qIdentity_44 D S.finsuppStrictBound a ζ hAlgebraMapEqMapPow_3 hs _ q hex.choose_spec hq]
  have hmxImpl : max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have aMemB : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ firstWronskianRatio D S.finsuppStrictBound c ∨
      firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold ToMultisetCondition; rw [if_pos hq]; exact h⟩
  have hem : firstPairValuationRatio S.finsuppStrictBound c = s / N := by unfold firstPairValuationRatio; rw [hN]
  have hValuation_5 : maxWronskianRatio D S.finsuppStrictBound c = T / N ^ 2 := by unfold maxWronskianRatio; rw [hN]
  have hPowIdentity_157 : maxWronskianRatio D S.finsuppStrictBound a = EvalPderivCondition / N ^ 2 := rfl
  have hpn : firstWronskianRatio D S.finsuppStrictBound c = S.finsuppStrictBound (coordinateWronskian D c 0 1) / N ^ 2 := by unfold firstWronskianRatio; rw [hN]
  have hmn : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) / N ^ 3 := by unfold scaledMinorValuationRatio; rw [hN]
  have hu : (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤
      max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2) := by
    have hByIdentity_826 : maxWronskianRatio D S.finsuppStrictBound c ≤ maxWronskianRatio D S.finsuppStrictBound a := by
      rw [hValuation_5, hPowIdentity_157]; exact (div_le_div_iff_of_pos_right (pow_pos hNLeP 2)).mpr hSupLeIdentity_2
    have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (mul_le_of_le_one_left' hq.le) hByIdentity_826
    rcases aMemB with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h hUnfoldIdentity_7) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.finsuppStrictBound (coordinateWronskian D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans hmxImpl
    rw [hpn, hPowIdentity_157, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos hNLeP _)] at h
    exact (mul_le_mul_right hSupLeIdentity_2 _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, hValuation_5, hpn, hmn, powIdentity_652] at aMemB
    rcases aMemB with h | h
    · have h' : s * T ≤ S.finsuppStrictBound (coordinateWronskian D c 0 1) * N := by
        rw [← mul_div_mul_right (S.finsuppStrictBound (coordinateWronskian D c 0 1)) (N ^ 2) hNLeP.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos hNLeP 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.finsuppStrictBound (coordinateWronskian D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.finsuppStrictBound (coordinateWronskian D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos hNLeP 3)).mp h
      have hm2Impl := (le_max_right _ _).trans hmxImpl
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos hNLeP _)] at hm2Impl
      exact (pow_le_pow_left₀ zero_le' h' 2).trans hm2Impl
  have hPrimrecSuccIdentity_4 : primrecSucc 1 = 0 := by have h := S.hPrimrecSuccEqZero 1; rwa [map_one] at h
  have hl1Impl : logLeNatAbs 1 = 0 := by
    have h := mulEqAdd_140 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have hSymbol_16 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hOneBound_37 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
  have hltInProof : logLeNatAbs (S.finsuppStrictBound 4) < 0 := by
    have h4 : S.finsuppStrictBound 4 < 1 := by rw [hOneBound_37]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have hValuationDistinct_35 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr hSymbol_16
    have h := withZeroNeZeroIffExistsLt hValuationDistinct_35 one_ne_zero (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccIdentity_4]) h4
    rw [hl1Impl] at h; exact h
  have hend : ∀ d, univSup_4 D (S.w d) (S.δ d) c ≤ padicIntIffValuation D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨hmdImpl, hbd2, hEps_29⟩ := hsmImpl (S.w d) (hNatDegreeStrictBound d)
    unfold padicIntIffValuation
    split_ifs with h1 h2
    · have hq1Impl : h1.choose = q :=
        qIdentity_40 D (S.w d) (S.δ d) a ζ hAlgebraMapEqMapPow_3 hs q _ (hNatDegreeStrictBound d) h1.choose_spec
      rw [hq1Impl]
      unfold maxNonnegativeNonnegative
      split_ifs with algebraMapInProof_156
      · exfalso
        obtain ⟨-, argumentInProof⟩ := hT'
        obtain ⟨hEps_25, hlg, -⟩ := argumentInProof d
        have hxd : xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) c := by
          rw [xi2, dif_pos h1, hq1Impl]
        obtain ⟨i, epsInProof_13, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c p.1 p.2))
        have hValuationDistinct_9 : coordinateWronskian D c p.1 p.2 ≠ 0 := by
          intro h0
          have h01Impl : S.w d (coordinateWronskian D c 0 1) ≤ S.w d (coordinateWronskian D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at h01Impl
          exact hscImpl.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h01Impl zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * coordinateWronskian D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (hscImpl.ne i) hValuationDistinct_9) (pow_ne_zero _ (hscImpl.ne 2))
        have distInProof_13 : S.w d y = firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c := by
          unfold firstPairValuationRatio maxWronskianRatio
          rw [hN, ← hbd2, hi, hp, powIdentity_652, hy, map_div₀, map_mul, map_pow]
        have hi0Impl : S.finsuppStrictBound (c i) ≤ s := by
          rcases epsInProof_13 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hMulEqBy_200 : S.finsuppStrictBound y ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
          rw [hem, hValuation_5, powIdentity_652, hy, map_div₀, map_mul, map_pow, hLtOfLeOfLtIdentity_7]
          exact (div_le_div_iff_of_pos_right (pow_pos hNLeP 3)).mpr (mul_le_mul' hi0Impl (isPreconnectedInProof_12 _ _))
        have hA : xi2 D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, distInProof_13, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine algebraMapInProof_156.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.finsuppStrictBound (y ^ 4) ≤ xi2 D S.finsuppStrictBound S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.finsuppStrictBound y ^ 4 ≤ (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 := pow_le_pow_left₀ zero_le' hMulEqBy_200 4
            _ = ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have hy4Impl : S.finsuppStrictBound (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := ltOfLtOfLeZeroLtIffLe_5 hEps_25 hA
        rw [S.size, map_mul, mulEqAdd_140 ((Valuation.ne_zero_iff _).mpr hSymbol_16) hy4Impl] at e1
        have e2 := ltOfLtOfLeZeroLtIffLe_5 hy4Impl hB0
        linarith
      · exact le_rfl
    · rw [qIdentity_44 D (S.w d) a ζ hAlgebraMapEqMapPow_3 hs _ q h2.choose_spec (hNatDegreeStrictBound d)]
    · exact absurd ⟨q, hNatDegreeStrictBound d⟩ h2
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := univSupEqDerivative D S.finsuppStrictBound S.δ0 c
  have hE : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) * N = padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ := by
    rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, integerInProof_15, mul_comm]
  refine ⟨equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine eRealLeDeg S a (fun d => max (padicIntIffValuation D (S.w d) (S.δ d) a ζ) (S.finsuppStrictBound 2 * X)) _ 1 fun d => ?_
  refine ⟨equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof c), ?_, ?_⟩
  · calc S.w d (equivPerm_51 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof c)) * maxCoordinateValuation (S.w d) a ^ 1
        = derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam mvPolynomialInProof c) := by rw [derivativeEqEquivPerm, integerInProof_15, pow_one, mul_comm]
      _ ≤ univSup_4 D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ mvPolynomialInProof)
      _ ≤ padicIntIffValuation D (S.w d) (S.δ d) a ζ := hend d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨hmdImpl, hbd2, hEps_29⟩ := hsmImpl (S.w d) (hNatDegreeStrictBound d)
  have hg : S.finsuppStrictBound 2 * X < S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof c)) * N := hE ▸ hbig
  have hEqInProof_35 : ∀ k i j, S.finsuppStrictBound (coordinateWronskian D (equivPermLam k c) i j) ≤ T := fun k i j => by
    rw [epsIdentity]; exact isPreconnectedInProof_12 _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < maxCoordinateValuation v a → v (c 0) < maxCoordinateValuation v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < maxCoordinateValuation v a → v (c 1) < maxCoordinateValuation v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : mvPolynomialInProof = 0 ∨ mvPolynomialInProof = 1 ∨ mvPolynomialInProof = 2 ∨ mvPolynomialInProof = 3 := by fin_cases mvPolynomialInProof <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < maxCoordinateValuation v a → v (c 2) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 0 c) = equivPerm_8 D δ (equivPermLam 0 c) := fun v δ h0 h2 =>
      equivPermIdentity_52 D v δ _ (by rw [integerInProof_15]; exact h0) (by rw [integerInProof_15]; exact h2)
    rw [e0 S.finsuppStrictBound S.δ0 (hc0 _ hm0) hLtOfLeOfLtIdentity_7] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ hmdImpl) hbd2]
    exact equivPermStrictBound_2 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 0 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _)
      (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7) (by show S.finsuppStrictBound (c 3) = N; exact hEps_31) hsN (hEqInProof_35 0)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < maxCoordinateValuation v a → v (c 3) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 1 c) = equivPerm_8 D δ (equivPermLam 1 c) := fun v δ h0 h2 =>
      equivPermIdentity_52 D v δ _ (by rw [integerInProof_15]; exact h0) (by rw [integerInProof_15]; exact h2)
    rw [e0 S.finsuppStrictBound S.δ0 (hc1 _ hm0) hEps_31] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ hmdImpl) hEps_29]
    exact equivPermStrictBound_2 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 1 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _)
      (by show S.finsuppStrictBound (c 3) = N; exact hEps_31) (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7) hsN (hEqInProof_35 1)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ s * T; rw [hPowEqOneLePow_13]; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 1 0) * T ≤ X * N ^ 4; rw [hPowEqOneLePow_13]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 2 c) = equivPerm_6 D δ (equivPermLam 2 c) := fun v δ h0 =>
      equivPermIdentity_20 D v δ _ (by rw [integerInProof_15]; exact h0)
    rw [e0 S.finsuppStrictBound S.δ0 hLtOfLeOfLtIdentity_7] at hg ⊢
    rw [e0 (S.w d) (S.δ d) hbd2]
    exact equivPermStrictBound_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 2 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7) (by show S.finsuppStrictBound (c 3) = N; exact hEps_31)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _) hsN (hEqInProof_35 2)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = maxCoordinateValuation v a →
        equivPerm_51 D v δ (equivPermLam 3 c) = equivPerm_6 D δ (equivPermLam 3 c) := fun v δ h0 =>
      equivPermIdentity_20 D v δ _ (by rw [integerInProof_15]; exact h0)
    rw [e0 S.finsuppStrictBound S.δ0 hEps_31] at hg ⊢
    rw [e0 (S.w d) (S.δ d) hEps_29]
    exact equivPermStrictBound_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ (equivPermLam 3 c) N s T X S.small (fun i => hφ _)
      (by show S.finsuppStrictBound (c 3) = N; exact hEps_31) (by show S.finsuppStrictBound (c 2) = N; exact hLtOfLeOfLtIdentity_7)
      (by show S.finsuppStrictBound (c 1) ≤ s; exact le_max_right _ _)
      (by show S.finsuppStrictBound (c 0) ≤ s; exact le_max_left _ _) hsN (hEqInProof_35 3)
      (by show N * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ s * T; rw [hPowEqOneLePow_13]; exact hP) hX1
      (by show S.finsuppStrictBound (coordinateWronskian D c 1 0) * T ≤ X * N ^ 4; rw [hPowEqOneLePow_13]; exact hX2) hg

theorem powEqZero_61 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def epsInProof_7 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def epsInProof_5 {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def epsInProof_6 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + epsInProof_5 b * b 3 ^ 4

def epsInProof_8 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * epsInProof_5 b * b 3 ^ 4 + epsInProof_6 b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem powEqMul_88 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    epsInProof_5 b ^ 2 = 2 * epsInProof_6 b := by
  unfold epsInProof_6 epsInProof_5
  linear_combination (-1 : F) * hE

theorem equivPermIdentity_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (h8Impl : (8 : F) ≠ 0) :
    equivPerm_6 D δ b - equivPerm_8 D δ b = (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := powEqZero_61 D b hE
  have hE2Impl : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h8Impl
    · exact h
  have hI2 : b 0 ^ 7 * scaledDifferentialMinor D δ b 2 + b 2 ^ 7 * scaledDifferentialMinor D δ b 0 = epsInProof_7 δ b * coordinateWronskian D b 1 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
      epsInProof_7]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hE2Impl
  have hP : b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
    simp only [coordinateWronskian, eighthPowerDifference]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * hE2Impl
  have hA : equivPerm_6 D δ b * b 0 ^ 7 = scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : equivPerm_8 D δ b * b 2 ^ 14 = b 0 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 +
      coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * scaledDifferentialMinor D δ b 0 +
    epsInProof_7 δ b * coordinateWronskian D b 1 3 - b 0 ^ 7 * scaledDifferentialMinor D δ b 2) * hI2 + coordinateWronskian D b 1 3 * b 2 ^ 8 * hP)

theorem equivPermEqPow_8 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8) =
      (epsInProof_7 δ b + epsInProof_6 b) ^ 2 -
        2 * (epsInProof_7 δ b + epsInProof_6 b) * epsInProof_6 b +
        2 * epsInProof_8 b := by
  have h := powEqMul_88 b hE
  unfold epsInProof_8 eighthPowerDifference
  unfold epsInProof_6 at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem leSupMemUnivLe_20 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ maxCoordinateValuation w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem mulLePow_115 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem powBoundInProof_1522 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ maxCoordinateValuation w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (leSupMemUnivLe_20 w b i) k

theorem powBoundInProof_1341 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem powBoundInProof_1155 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) (k : Fin 4) :
    w (scaledDifferentialMinor D δ b k) ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := by
  have h : scaledMinorValuationRatio D w δ b k ≤ maxScaledMinorRatio D w δ b := Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)
  unfold scaledMinorValuationRatio at h
  calc w (scaledDifferentialMinor D δ b k) = w (scaledDifferentialMinor D δ b k) / maxCoordinateValuation w b ^ 3 * maxCoordinateValuation w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := mul_le_mul' h le_rfl

theorem powBoundInProof_1861 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ maxCoordinateValuation w b ^ 4 :=
  Valuation.map_sub_le _ (powBoundInProof_1522 w b i 4) (powBoundInProof_1522 w b j 4)

theorem powBoundInProof_1125 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (epsInProof_5 b) ≤ maxCoordinateValuation w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (powBoundInProof_1522 w b 0 4)
    (powBoundInProof_1522 w b 3 4)) (powBoundInProof_1522 w b 1 4)) (powBoundInProof_1522 w b 2 4)

theorem powBoundInProof_1099 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (epsInProof_6 b) ≤ maxCoordinateValuation w b ^ 8 :=
  Valuation.map_add_le _ (mulLePow_115 w (powBoundInProof_1861 w b 0 1) (powBoundInProof_1861 w b 0 2))
    (mulLePow_115 w (powBoundInProof_1125 w b) (powBoundInProof_1522 w b 3 4))

theorem powBoundInProof_1583 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (epsInProof_8 b) ≤ maxCoordinateValuation w b ^ 16 := by
  have hPR := mulLePow_115 w (powBoundInProof_1861 w b 0 1) (powBoundInProof_1861 w b 0 2)
  unfold epsInProof_8
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact mulLePow_115 w (mulLePow_115 w hPR (powBoundInProof_1125 w b)) (powBoundInProof_1522 w b 3 4)
  · exact mulLePow_115 w (powBoundInProof_1099 w b) (powBoundInProof_1522 w b 3 8)
  · exact mulLePow_115 w hPR (Valuation.map_add_le _
      (mulLePow_115 w (powBoundInProof_1861 w b 0 1) (powBoundInProof_1522 w b 2 4))
      (mulLePow_115 w (powBoundInProof_1861 w b 0 2) (powBoundInProof_1522 w b 1 4)))
  · have h := mulLePow_115 w (mulLePow_115 w hPR (powBoundInProof_1522 w b 1 4))
      (powBoundInProof_1522 w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * maxCoordinateValuation w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = maxCoordinateValuation w b ^ 16 := by rw [one_mul]

theorem valueNeZero_672 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem addLePow_219 (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (epsInProof_7 δ b + epsInProof_6 b) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 2 (by norm_num)
  have hY : epsInProof_6 b = epsInProof_5 b ^ 2 / 2 := by
    rw [powEqMul_88 b hE]; field_simp
  rw [hY]
  exact h

theorem powBoundInProof_1006 (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (epsInProof_7 δ b) ≤ maxCoordinateValuation w b ^ 8 := by
  have h := addLePow_219 hR K w δ hw hap b hE
  have e : epsInProof_7 δ b = (epsInProof_7 δ b + epsInProof_6 b) - epsInProof_6 b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (powBoundInProof_1099 w b)

theorem equivPermLePow (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * maxCoordinateValuation w b ^ 16 := by
  have he := addLePow_219 hR K w δ hw hap b hE
  have hY := powBoundInProof_1099 w b
  have hZImpl := powBoundInProof_1583 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [equivPermEqPow_8 δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (epsInProof_7 δ b + epsInProof_6 b) ^ 2 ≤ (w 2 * maxCoordinateValuation w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * maxCoordinateValuation w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * maxCoordinateValuation w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (epsInProof_7 δ b + epsInProof_6 b) * w (epsInProof_6 b)
        ≤ w 2 * (w 2 * maxCoordinateValuation w b ^ 8) * maxCoordinateValuation w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * maxCoordinateValuation w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * maxCoordinateValuation w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl hZImpl

theorem equivPermLeMax_13 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : maxCoordinateValuation w b ≠ 0) (h0 : w (b 0) = maxCoordinateValuation w b)
    (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_6 D δ b - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  set n := maxCoordinateValuation w b with natDegreeInProof_33
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have hb0Impl : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h8Impl : (8 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 8 (by norm_num)
  have hp := powBoundInProof_1341 D w b hn 1 3
  have hm := powBoundInProof_1155 D w δ b hn 2
  have hH := powBoundInProof_1006 hR K w δ hw hap b hE
  have het := equivPermLePow hR K w δ hw hap b hE
  have hep : maxWronskianRatio D w b ≤ T := le_max_left _ _
  have hjm : maxScaledMinorRatio D w δ b ≤ T := le_max_right _ _
  have hnum : w (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (coordinateWronskian D b 1 3) ^ 2 * w (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (epsInProof_7 δ b) * w (scaledDifferentialMinor D δ b 2) * w (coordinateWronskian D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [equivPermIdentity_48 D δ b hE hb0Impl hb2 h8Impl, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have hPowNePowNeZero_2 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr hPowNePowNeZero_2)]
  exact hnum

theorem mapMulMulLeOfLeOneLeftLe {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem powLeMax_76 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : maxCoordinateValuation w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (scaledDifferentialMinor D δ' b k ^ 2 - scaledDifferentialMinor D δ b k ^ 2) ≤
      w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 * maxCoordinateValuation w b ^ 6 := by
  set n := maxCoordinateValuation w b
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have h8Impl : w 8 ≤ 1 := le_trans (mapMulMulLeOfLeOneLeftLe w hw) hw
  have hd := subLePow_5 D w δ δ' φ b h k
  have hd' : w (scaledDifferentialMinor D δ' b k - scaledDifferentialMinor D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (scaledDifferentialMinor D δ b k) ≤ T * n ^ 3 :=
    le_trans (powBoundInProof_1155 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (scaledDifferentialMinor D δ' b k + scaledDifferentialMinor D δ b k) ≤ T * n ^ 3 := by
    have e : scaledDifferentialMinor D δ' b k + scaledDifferentialMinor D δ b k = (scaledDifferentialMinor D δ' b k - scaledDifferentialMinor D δ b k) + 2 * scaledDifferentialMinor D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' h8Impl)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : scaledDifferentialMinor D δ' b k ^ 2 - scaledDifferentialMinor D δ b k ^ 2 =
      (scaledDifferentialMinor D δ' b k - scaledDifferentialMinor D δ b k) * (scaledDifferentialMinor D δ' b k + scaledDifferentialMinor D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem equivPermLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : maxCoordinateValuation w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = maxCoordinateValuation w b) :
    w (equivPerm_6 D δ' b - equivPerm_6 D δ b) * maxCoordinateValuation w b ≤ w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hs := powLeMax_76 D w δ δ' φ b hw hn h 0
  have e : equivPerm_6 D δ' b - equivPerm_6 D δ b = (scaledDifferentialMinor D δ' b 0 ^ 2 - scaledDifferentialMinor D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold equivPerm_6; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show maxCoordinateValuation w b ^ 7 = maxCoordinateValuation w b ^ 6 * maxCoordinateValuation w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem equivPermLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : maxCoordinateValuation w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_8 D δ' b - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤ w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hs := powLeMax_76 D w δ δ' φ b hw hn h 2
  have e : equivPerm_8 D δ' b - equivPerm_8 D δ b = b 0 ^ 7 * (scaledDifferentialMinor D δ' b 2 ^ 2 - scaledDifferentialMinor D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold equivPerm_8; rw [div_sub_div_same]; congr 1; ring
  have hb := powBoundInProof_1522 w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (scaledDifferentialMinor D δ' b 2 ^ 2 - scaledDifferentialMinor D δ b 2 ^ 2) * maxCoordinateValuation w b
      ≤ maxCoordinateValuation w b ^ 7 * (w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 * maxCoordinateValuation w b ^ 6) * maxCoordinateValuation w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 * maxCoordinateValuation w b ^ 14 := by
      rw [show maxCoordinateValuation w b ^ 14 = maxCoordinateValuation w b ^ 7 * maxCoordinateValuation w b ^ 6 * maxCoordinateValuation w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def epsInProof_11 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem equivPermIdentity_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : equivPerm_6 D δ (epsInProof_11 b) = equivPerm_6 D δ b := by
  simp only [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
    epsInProof_11]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem matrixDetFinThreeEq_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ (epsInProof_11 b) 2 = scaledDifferentialMinor D δ b 1 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, epsInProof_11]
  simp [Fin.succAbove, Fin.lt_def]

theorem powIdentity_657 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h8Impl : (8 : F) ≠ 0) :
    b 1 ^ 7 * coordinateWronskian D b 1 3 + b 2 ^ 7 * coordinateWronskian D b 2 3 = b 0 ^ 7 * coordinateWronskian D b 0 3 := by
  have hD := powEqZero_61 D b hE
  have hE2Impl : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h8Impl
    · exact h
  simp only [coordinateWronskian]
  linear_combination (-(D (b 3))) * hE + (b 3) * hE2Impl

theorem equivPermIdentity_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (h8Impl : (8 : F) ≠ 0) :
    equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b =
      (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) * coordinateWronskian D b 0 3 *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * epsInProof_7 δ b *
        (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) := by
  have hEImpl : epsInProof_11 b 0 ^ 8 + epsInProof_11 b 3 ^ 8 =
      epsInProof_11 b 1 ^ 8 + epsInProof_11 b 2 ^ 8 := by
    simp only [epsInProof_11]; simp; linear_combination hE
  have k1Impl := equivPermIdentity_48 D δ b hE h0 h2 h8Impl
  have k2Impl := equivPermIdentity_48 D δ (epsInProof_11 b) hEImpl (by simpa [epsInProof_11] using h0)
    (by simpa [epsInProof_11] using h1) h8Impl
  rw [equivPermIdentity_54, matrixDetFinThreeEq_11] at k2Impl
  have hH : epsInProof_7 δ (epsInProof_11 b) = epsInProof_7 δ b := by
    unfold epsInProof_7 epsInProof_11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hplImpl : coordinateWronskian D (epsInProof_11 b) 1 3 = coordinateWronskian D b 2 3 := by simp [coordinateWronskian, epsInProof_11]
  have hbe : eighthPowerDifference (epsInProof_11 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [eighthPowerDifference, epsInProof_11]
  have hb : epsInProof_11 b 0 = b 0 ∧ epsInProof_11 b 2 = b 1 := by simp [epsInProof_11]
  rw [hH, hplImpl, hbe, hb.1, hb.2] at k2Impl
  have hdimLe := powIdentity_657 D b hE h8Impl
  have key : equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b =
      (equivPerm_6 D δ b - equivPerm_8 D δ b) - (equivPerm_6 D δ b - equivPerm_8 D δ (epsInProof_11 b)) := by ring
  rw [key, k1Impl, k2Impl, ← sub_eq_zero]
  have e : (coordinateWronskian D b 1 3 ^ 2 * (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (coordinateWronskian D b 2 3 ^ 2 * (epsInProof_7 δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * epsInProof_7 δ b * scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) * coordinateWronskian D b 0 3 *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * epsInProof_7 δ b * (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 -
        scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14)) =
      (epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * coordinateWronskian D b 1 3 + b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * coordinateWronskian D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold eighthPowerDifference
    field_simp
    ring
  rw [e, hdimLe, sub_self, mul_zero, zero_div]

theorem powLeC_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem mulLeC_3 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem equivPermLeMax_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : maxCoordinateValuation w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = maxCoordinateValuation w b) (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  set n := maxCoordinateValuation w b with natDegreeInProof_33
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h8Impl : (8 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 8 (by norm_num)
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (powBoundInProof_1341 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (powBoundInProof_1155 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := powBoundInProof_1006 hR K w δ hw hap b hE
  have het := equivPermLePow hR K w δ hw hap b hE
  rw [equivPermIdentity_18 D δ b hE h0 hb1 hb2 h8Impl]
  refine mulLeC_3 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((epsInProof_7 δ b ^ 2 - eighthPowerDifference b * (b 0 ^ 8 - b 2 ^ 8)) * coordinateWronskian D b 0 3 *
        (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (coordinateWronskian D b 1 3 * b 1 ^ 7 - coordinateWronskian D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (hplImpl 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (hplImpl 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (hplImpl 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using powLeC_4 w (k := 1) hn e1 hx
  · have q1Impl : w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine powLeC_4 w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (hplImpl 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q2Impl : w (scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine powLeC_4 w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (hplImpl 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := mulLeC_3 w q1Impl q2Impl
    rw [map_mul, map_mul]
    calc w 2 * w (epsInProof_7 δ b) *
          w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (scaledDifferentialMinor D δ b 2 * coordinateWronskian D b 1 3 / b 2 ^ 14 - scaledDifferentialMinor D δ b 1 * coordinateWronskian D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem leAntisymmSupLeEq_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = maxCoordinateValuation (S.w d) b) : S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound b := by
  refine le_antisymm (leSupMemUnivLe_20 _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := eqOrNeZeroLtIffLt S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (leSupMemUnivLe_20 (S.w d) b j) (not_le.mpr h')

theorem maxLeX_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : NumberFieldFinrankCondition_5 S a ζ X)
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q)) (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q) < 1) :
    max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [xi2, dif_neg hno, dif_neg algebraMapInProof_186] at h
  rw [show max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 =
    (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def EquivPermCondition_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = maxCoordinateValuation w c → w (equivPerm_6 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = maxCoordinateValuation w c → w (equivPerm_8 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = maxCoordinateValuation w c → w (equivPerm_8 D δ (epsInProof_11 c) - u * g) * n ≤ B)

theorem mulEqAdd_141 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem powEqMul_53 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    have h := mulEqAdd_141 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, mulEqAdd_141 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem subIdentity_310 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  have h := mulEqAdd_141 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem leAntisymmZeroLeLe_4 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (xLtY hx (not_le.mp hlt) hy))

theorem univIdentity_64 {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    logLeNatAbs (Finset.univ.sup fun i => S.w d (g i)) = logLeNatAbs (Finset.univ.sup fun i => S.finsuppStrictBound (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, logLeNatAbs (v x) = logLeNatAbs (v' x)) →
      logLeNatAbs (Finset.univ.sup fun i => v (g i)) ≤ logLeNatAbs (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' hvImpl
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', hvImpl]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact leAntisymmZeroLeLe_4 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem mulIdentity_1469 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      subMemSubmodule a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem mulIdentity_1455 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    coordinateWronskian D (fun k => u k * a (σ k)) i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
  simp only [coordinateWronskian, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem algebraMapBound_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    maxWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) ≤ maxWronskianRatio D v a := by
  have hvImpl : v (algebraMap K F z) = 1 := oneIdentity_198 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := mulIdentity_1469 a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [hvImpl]
  unfold maxWronskianRatio
  rw [oneIdentityMaxIdentityEq v a hvImpl q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, mulIdentity_1455 D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (coordinateWronskian D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem algebraMapMax (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_156 : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨hChartMonicDistinct, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hFderivDistinct, hlg, -⟩ := hdir d
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dif_neg hno, dif_neg algebraMapInProof_186]
  have hTne : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≠ 0 := by
    intro h0; apply hChartMonicDistinct; rw [hx0, h0]; simp
  have hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := hx ▸ hFderivDistinct
  have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ≤ 1 := by
    unfold firstPairValuationRatio
    by_cases hN : maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (leSupMemUnivLe_20 _ _ 0) (leSupMemUnivLe_20 _ _ 1)
  have hep := algebraMapBound_20 D (S.w d) a z hz q
  have hR : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans algebraMapInProof_156 ?_
    have h1 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)
        ≤ maxWronskianRatio D (S.w d) a := by
      calc _ ≤ 1 * maxWronskianRatio D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have hAevalDistinct_5 : (S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => hZImpl (le_antisymm (h0 ▸ hR) zero_le')
  have hSymbol_10 : S.w d 2 ≠ 0 := by intro h0; apply hAevalDistinct_5; simp [h0]
  have hSymbol : maxWronskianRatio D (S.w d) a ≠ 0 := by intro h0; apply hAevalDistinct_5; simp [h0]
  have l1 := leAntisymmZeroLeLe_4 hZImpl hR
  rw [← hx, hlg, hx0, powEqMul_53 hTne,
    powEqMul_53 (mul_ne_zero hSymbol_10 (pow_ne_zero _ hSymbol)),
    mulEqAdd_141 hSymbol_10 (pow_ne_zero _ hSymbol), powEqMul_53 hSymbol] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := by simpa using S.hPrimrecSuccEqZero 1
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have valuationInProof_86 : logLeNatAbs (S.finsuppStrictBound 2) < logLeNatAbs 1 :=
    withZeroNeZeroIffExistsLt hw0 one_ne_zero (by rw [S.hPrimrecSuccEqZero, hPrimrecSuccIdentity_4]) hsmImpl
  have hl1Impl : logLeNatAbs (1 : Γ) = 0 := by
    have h := mulEqAdd_141 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, maxCoordinateValuation v a ≠ 0 := fun v h0 => by
    have h1 := leSupMemUnivLe_20 v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (coordinateWronskian D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.atTopAlgebraMap 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (coordinateWronskian D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have hEps_16 : logLeNatAbs (maxWronskianRatio D (S.w d) a) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) := by
    unfold maxWronskianRatio
    rw [subIdentity_310 (hP _) (pow_ne_zero _ (hN _)),
      subIdentity_310 (hP _) (pow_ne_zero _ (hN _)),
      powEqMul_53 (hN _), powEqMul_53 (hN _),
      univIdentity_64 S d (fun p : Fin 4 × Fin 4 => coordinateWronskian D a p.1 p.2) (0, 1)
        (hs.atTopAlgebraMap 0 1 (by decide))]
    unfold maxCoordinateValuation
    rw [univIdentity_64 S d a 0 (hs.ne 0)]
  have hValueNeZero_27 : logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) ≤ logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a)) :=
    leAntisymmZeroLeLe_4 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem algebraMapEqUnivSup_2 (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) = univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold padicIntIffValuation
  by_cases h : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
        maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) h.choose) := by
      unfold xi2; rw [dif_pos h]
    unfold maxNonnegativeNonnegative
    split_ifs with algebraMapInProof_156
    · exact (algebraMapMax hT K F D S a z hz hs hno algebraMapInProof_186 d h.choose hx algebraMapInProof_156).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩

theorem maxIdentity_94 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairValuationRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < maxCoordinateValuation w c := lt_of_le_of_lt zero_le' hlt
  unfold firstPairValuationRatio
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem maxIdentity_160 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio w (subMemSubmodule a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = maxCoordinateValuation w a := by
  have hζ : w (algebraMap K F z) = 1 := oneIdentity_198 w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (subMemSubmodule a (algebraMap K F z) q 0)) (w (subMemSubmodule a (algebraMap K F z) q 1)) =
      maxCoordinateValuation w a := fun q => by
    rw [← oneIdentityMaxIdentityEq w a hζ q]
    exact maxIdentity_94 w _ fun h => algebraMapInProof_186 ⟨q, h⟩
  have hEps_7 := P (0, false)
  have hEps_9 := P (0, true)
  have hEps_6 := P (1, false)
  have hEps_5 := P (1, true)
  have hEps_4 := P (2, false)
  have hEps_8 := P (2, true)
  simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at hEps_7 hEps_9 hEps_6 hEps_5 hEps_4 hEps_8
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem oneBound_284 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem addLeOne_4 {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem subLtOne_12 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := oneIdentity_198 w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => oneBound_284 w _
  have ofNatCond : w (4 : F) ≤ 1 := by simpa using hn 4
  have hCardEqCardImageLe_5 : w (14 : F) ≤ 1 := by simpa using hn 14
  have hEps_19 : w (28 : F) ≤ 1 := by simpa using hn 28
  have hEps_17 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    addLeOne_4 w (addLeOne_4 w (addLeOne_4 w (addLeOne_4 w
      (addLeOne_4 w (addLeOne_4 w (addLeOne_4 w ofNatCond hx hCardEqCardImageLe_5) hx hEps_19) hx hEps_17)
      hx hEps_19) hx hCardEqCardImageLe_5) hx ofNatCond) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have h8Impl : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd h8Impl (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem addLeMul_45 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have haddImpl := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at haddImpl hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := haddImpl 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) hd1Impl
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem algebraMapBound_43 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with tgInProof
  have hζ : ζ ^ 8 = -1 := by rw [tgInProof, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := oneIdentity_198 w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast valueNeZero_672 (K := K) (F := F) 2 (by norm_num)
  have hValuationDistinct_13 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hR2Impl := (hR K F w δ hw hap).2 ζ (subLtOne_12 w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at hR2Impl
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := hR2Impl.trans hrhs
  have hExpBound_9 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr hValuationDistinct_13)]
    exact addLeMul_45 w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ hExpBound_9 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem algebraMapIdentity_562 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def epsInProof_3 {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem mulBoundInProof_305 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hvImpl : w ζ = 1) (x : F) :
    w (epsInProof_3 δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, hvImpl, one_mul] at h
  exact h

def epsInProof_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (epsInProof_3 δ ζ (b 3) * coordinateWronskian D b 1 2 + epsInProof_3 δ ζ (b 1) * coordinateWronskian D b 2 3))

def epsInProof {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (epsInProof_3 δ ζ (b 1) * coordinateWronskian D b 0 3 - epsInProof_3 δ ζ (b 3) * coordinateWronskian D b 0 1)

theorem powIdentity_1023 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 0 = -(ζ ^ 2 * scaledDifferentialMinor D δ b 0) - ζ * (4 * δ ζ) * (b 2 * coordinateWronskian D b 1 3) +
      epsInProof_4 D δ ζ b := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
    epsInProof_4, epsInProof_3, evalEqZero_3]
  simp [Fin.succAbove, hD]
  ring

theorem powIdentity_809 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 2 = -(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3) +
      epsInProof D δ ζ b := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, coordinateWronskian,
    epsInProof, epsInProof_3, evalEqZero_3]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem equivPermEqPow_7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    equivPerm_6 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_6 D δ b =
      (b 2 * coordinateWronskian D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 0 - 2 * scaledDifferentialMinor D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * coordinateWronskian D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * coordinateWronskian D b 1 3) - 2 * ζ ^ 4 * (b 1 * coordinateWronskian D b 2 3)) +
        2 * (-(ζ ^ 2 * scaledDifferentialMinor D δ b 0) - ζ * (4 * δ ζ) * (b 2 * coordinateWronskian D b 1 3)) *
          epsInProof_4 D δ ζ b + epsInProof_4 D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := powIdentity_1023 D δ ζ hD b
  have hc : equivPerm_6 D δ (evalEqZero_3 ζ 2 b) * b 0 ^ 7 = scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * coordinateWronskian D b 1 3 * coordinateWronskian D b 1 2 := by
    have e : equivPerm_6 D δ (evalEqZero_3 ζ 2 b) = (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * coordinateWronskian D b 1 3 * coordinateWronskian D b 1 2) / b 0 ^ 7 := by
      unfold equivPerm_6
      congr 1
      simp [evalEqZero_3, coordinateWronskian, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : equivPerm_6 D δ b * b 0 ^ 7 = scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold epsInProof_4 coordinateWronskian at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * scaledDifferentialMinor D δ b 0)) * hζ

theorem equivPermEqPow_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    equivPerm_8 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_8 D δ b =
      (coordinateWronskian D b 1 3 * (2 * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * coordinateWronskian D b 1 3) +
               2 * ζ ^ 4 * (coordinateWronskian D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3)) *
          epsInProof D δ ζ b + epsInProof D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := powIdentity_809 D δ ζ hD b
  have hc : equivPerm_8 D δ (evalEqZero_3 ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * coordinateWronskian D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * coordinateWronskian D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * coordinateWronskian D b 3 1)) := by
    have e : equivPerm_8 D δ (evalEqZero_3 ζ 2 b) = (b 0 ^ 7 * scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * coordinateWronskian D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * coordinateWronskian D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * coordinateWronskian D b 3 1))) / b 2 ^ 14 := by
      unfold equivPerm_8
      congr 1
      simp [evalEqZero_3, coordinateWronskian, hD, eighthPowerDifference]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : equivPerm_8 D δ b * b 2 ^ 14 = b 0 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 +
      coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold epsInProof coordinateWronskian eighthPowerDifference at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * scaledDifferentialMinor D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem mulBoundInProof_391 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem mulLeC_7 {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem powEqMax_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (coordinateWronskian D b i j) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 2) ∧
      (∀ k, w (scaledDifferentialMinor D δ b k) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3) ∧
      (∀ i j k, w (b i * coordinateWronskian D b j k) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3) ∧
      ∀ i j k, w (epsInProof_3 δ ζ (b i) * coordinateWronskian D b j k) ≤
        w 2 * (max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3) := by
  have hvImpl : w ζ = 1 := oneIdentity_198 w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, hvImpl, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 2 := fun i j =>
    (powBoundInProof_1341 D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, hvImpl, hs1, ?_, ?_, ?_, hplImpl, fun k =>
    (powBoundInProof_1155 D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (mulBoundInProof_391 w (leSupMemUnivLe_20 w b i) (hplImpl j k)).trans (le_of_eq ?_)
    (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl
  · intro i j k
    refine (mulBoundInProof_391 w ((mulBoundInProof_305 w δ hap ζ hvImpl (b i)).trans
      (mul_le_mul' le_rfl (leSupMemUnivLe_20 w b i))) (hplImpl j k)).trans (le_of_eq ?_)
    (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl

theorem equivPermLeMax_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) (h0 : w (b 0) = maxCoordinateValuation w b) :
    w (equivPerm_6 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hb0Impl : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, hvImpl, hs1, hs2Impl, h4, degreeOfInProof_2, -, hmi, hbpImpl, hE⟩ :=
    powEqMax_5 D w δ hw hap ζ hζ hk b hn
  rw [equivPermEqPow_7 D δ ζ hζ hD b hb0Impl]
  set n := maxCoordinateValuation w b
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (epsInProof_4 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold epsInProof_4
    rw [Valuation.map_neg]
    exact (mulBoundInProof_391 w (mulBoundInProof_391 w degreeOfInProof_2 hvImpl.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * scaledDifferentialMinor D δ b 0) - ζ * (4 * δ ζ) * (b 2 * coordinateWronskian D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (mulBoundInProof_391 w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w hvImpl.le h4) (hbpImpl 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 0 - 2 * scaledDifferentialMinor D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * coordinateWronskian D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * coordinateWronskian D b 1 3) - 2 * ζ ^ 4 * (b 1 * coordinateWronskian D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact mulBoundInProof_391 w le_rfl (hmi 0)
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (hz 2).le hs2Impl) (hbpImpl 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 7).le) hs1)
        (hbpImpl 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 4).le) (hbpImpl 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine mulLeC_7 w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (mulBoundInProof_391 w (hbpImpl 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem equivPermLeMax_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hPowIdentity_16 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : maxCoordinateValuation w b ≠ 0)
    (h2 : w (b 2) = maxCoordinateValuation w b) :
    w (equivPerm_8 D δ (evalEqZero_3 ζ 2 b) - ζ ^ 4 * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, hvImpl, hs1, hs2Impl, h4, degreeOfInProof_2, hplImpl, hmi, hbpImpl, hE⟩ :=
    powEqMax_5 D w δ hw hap ζ hζ hk b hn
  rw [equivPermEqPow_14 D δ ζ hζ hD b hPowIdentity_16 hb2]
  have hAevalEqPow := powBoundInProof_1522 w b
  have hle := leSupMemUnivLe_20 w b
  set n := maxCoordinateValuation w b
  set T := max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (epsInProof D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold epsInProof
    exact (mulBoundInProof_391 w (mulBoundInProof_391 w degreeOfInProof_2 hvImpl.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (mulBoundInProof_391 w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w hvImpl.le h4) (hbpImpl 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have emptyInProof_10 : w (2 * (-(ζ ^ 2 * scaledDifferentialMinor D δ b 2) + ζ * (4 * δ ζ) * (b 0 * coordinateWronskian D b 1 3)) *
      epsInProof D δ ζ b + epsInProof D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl
  have coreCondition_54 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hAevalEqPow 3 8) (hAevalEqPow 2 8)
  have hQ : w (2 * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * scaledDifferentialMinor D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * coordinateWronskian D b 1 3) +
      2 * ζ ^ 4 * (coordinateWronskian D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hmi 2)) (hAevalEqPow 0 8)).trans
        (le_of_eq (by (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w (mulBoundInProof_391 w
        (mulBoundInProof_391 w le_rfl (hz 3).le) hs1) (hmi 2)) (hAevalEqPow 0 8)).trans
        (le_of_eq (by (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((mulBoundInProof_391 w (hz 2).le hs2Impl).trans (le_of_eq (one_mul _)))
          ((mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (mulBoundInProof_391 w hf (mulBoundInProof_391 w (hAevalEqPow 0 9) (hplImpl 1 3))).trans
        (le_of_eq (by (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 4).le) (mulBoundInProof_391 w
        (mulBoundInProof_391 w (hplImpl 1 3) (hle 0)) coreCondition_54)).trans
        (le_of_eq (by (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl))
    · exact (mulBoundInProof_391 w (mulBoundInProof_391 w le_rfl (hz 4).le) (mulBoundInProof_391 w
        (mulBoundInProof_391 w (hAevalEqPow 2 8) (hle 3)) (hplImpl 0 1))).trans
        (le_of_eq (by (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl))
  refine mulLeC_7 w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (mulBoundInProof_391 w (hplImpl 1 3) hQ).trans (le_of_eq (by
      (try simp only [pow_succ, pow_zero, one_mul]) <;> ac_rfl))
  · exact (mulBoundInProof_391 w (hAevalEqPow 0 7) emptyInProof_10).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem equivPermIdentity_50 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    (w (b 0) = maxCoordinateValuation w b → w (equivPerm_6 D δ (evalEqZero_3 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ (evalEqZero_3 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => equivPermLeMax_16 D w δ hw hap _ hζ (algebraMapIdentity_562 D z) hk b hn h0,
    fun hE h2 => equivPermLeMax_11 D w δ hw hap _ hζ (algebraMapIdentity_562 D z) hk b hE hn h2⟩

theorem algebraMapIdentity_388 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem algebraMapIdentity_567 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * scaledDifferentialMinor D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem algebraMapIdentity_418 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (scaledDifferentialMinor D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem epsIdentity_2 {F : Type} [Field F] (z b1Impl b2Impl b3Impl d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * b2Impl * (b1Impl * d3 - b3Impl * d1) + (b2Impl * eps + 4 * e) * (b1Impl * d3 - b3Impl * d1)) ^ 2
    + b3Impl * (z * b2Impl) * (b3Impl * d1 - b1Impl * d3) * (z * b2Impl * d1 - b1Impl * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + b1Impl * b2Impl * (b1Impl * d3 - b3Impl * d1) * (b2Impl * d3 - b3Impl * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * b2Impl * (b1Impl * d3 - b3Impl * d1) * m0) - b1Impl * b2Impl * (b1Impl * d3 -
        b3Impl * d1) * (b2Impl * d3 - b3Impl * d2))) - z * (((b2Impl * eps + 4 * e) * (b1Impl * d3 -
        b3Impl * d1)) * (2 * (-z * m0 + z ^ 5 * b2Impl * (b1Impl * d3 - b3Impl * d1)) + (b2Impl * eps +
        4 * e) * (b1Impl * d3 - b3Impl * d1)))) := by
  linear_combination (
    b1Impl ^ 2*b2Impl ^ 2*d3 ^ 2*eps ^ 2 + 2*b1Impl ^ 2*b2Impl ^ 2*d3 ^ 2*eps*z ^ 5 +
    b1Impl ^ 2*b2Impl ^ 2*d3 ^ 2*z ^ 10 - b1Impl ^ 2*b2Impl*b3Impl*d2*d3*z ^ 10 + b1Impl ^ 2*b2Impl*b3Impl*d2*d3*z ^ 2 +
    8*b1Impl ^ 2*b2Impl*d3 ^ 2*e*eps + 8*b1Impl ^ 2*b2Impl*d3 ^ 2*e*z ^ 5 + 16*b1Impl ^ 2*d3 ^ 2*e ^ 2 -
    2*b1Impl*b2Impl ^ 2*b3Impl*d1*d3*eps ^ 2 - 4*b1Impl*b2Impl ^ 2*b3Impl*d1*d3*eps*z ^ 5 - b1Impl*b2Impl ^ 2*b3Impl*d1*d3*z ^ 10 -
    b1Impl*b2Impl ^ 2*b3Impl*d1*d3*z ^ 2 + b1Impl*b2Impl*b3Impl ^ 2*d1*d2*z ^ 10 - b1Impl*b2Impl*b3Impl ^ 2*d1*d2*z ^ 2 -
    16*b1Impl*b2Impl*b3Impl*d1*d3*e*eps - 16*b1Impl*b2Impl*b3Impl*d1*d3*e*z ^ 5 - 2*b1Impl*b2Impl*d3*eps*m0*z +
    2*b1Impl*b2Impl*d3*m0*z ^ 14 - 2*b1Impl*b2Impl*d3*m0*z ^ 6 - 32*b1Impl*b3Impl*d1*d3*e ^ 2 - 8*b1Impl*d3*e*m0*z +
    b2Impl ^ 2*b3Impl ^ 2*d1 ^ 2*eps ^ 2 + 2*b2Impl ^ 2*b3Impl ^ 2*d1 ^ 2*eps*z ^ 5 + b2Impl ^ 2*b3Impl ^ 2*d1 ^ 2*z ^ 2
    + 8*b2Impl*b3Impl ^ 2*d1 ^ 2*e*eps + 8*b2Impl*b3Impl ^ 2*d1 ^ 2*e*z ^ 5 + 2*b2Impl*b3Impl*d1*eps*m0*z -
    2*b2Impl*b3Impl*d1*m0*z ^ 14 + 2*b2Impl*b3Impl*d1*m0*z ^ 6 + 16*b3Impl ^ 2*d1 ^ 2*e ^ 2 + 8*b3Impl*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem epsEqPow {F : Type} [Field F] (z b0Impl b1Impl b2Impl b3Impl d0 d1 d3 prodEqMul eps e : F)
    (hz : z ^ 8 = -1) (hE : b0Impl ^ 8 + b3Impl ^ 8 = b1Impl ^ 8 + b2Impl ^ 8) :
    (z * b0Impl) ^ 7 * (-z * (prodEqMul + z ^ 4 * b0Impl * (b1Impl * d3 - b3Impl * d1)) + -((b0Impl * eps +
    4 * e) * (b1Impl * d3 - b3Impl * d1))) ^ 2 + (b3Impl * d1 - b1Impl * d3) * ((z * b2Impl) ^ 8 * b1Impl * (z * b0Impl * d3
    - b3Impl * (z * d0)) + ((z * b0Impl) ^ 8 - b3Impl ^ 8) * (z * b0Impl) * (b3Impl * d1 - b1Impl * d3)) =
      z ^ 14 * (z ^ 11 * (
        b0Impl ^ 7 * prodEqMul ^ 2 + (b1Impl * d3 - b3Impl * d1) * (b2Impl ^ 8 * b3Impl * (b0Impl * d1 - b1Impl * d0) + (b0Impl ^ 8 -
        b1Impl ^ 8) * b0Impl * (b1Impl * d3 - b3Impl * d1))) +
        2 * (z ^ 11 * (z ^ 4 * b0Impl ^ 8 * (b1Impl * d3 - b3Impl * d1) * prodEqMul - (b0Impl ^ 8 -
        b1Impl ^ 8) * b0Impl * (b1Impl * d3 - b3Impl * d1) ^ 2 - b2Impl ^ 8 * b3Impl * (b0Impl * d1 - b1Impl * d0) * (b1Impl * d3 -
        b3Impl * d1))) - z * b0Impl ^ 7 * (-((b0Impl * eps + 4 * e) * (b1Impl * d3 - b3Impl * d1)) * (2 * (-z * (prodEqMul
        + z ^ 4 * b0Impl * (b1Impl * d3 - b3Impl * d1))) + -((b0Impl * eps + 4 * e) * (b1Impl * d3 - b3Impl * d1))))) := by
  linear_combination (
    -z*(-b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2*eps*z ^ 11 -
    b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2*z ^ 16 - b0Impl ^ 9*b1Impl ^ 2*d3 ^ 2 + 2*b0Impl ^ 9*b1Impl*b3Impl*d1*d3*eps ^ 2*z ^ 6 +
    4*b0Impl ^ 9*b1Impl*b3Impl*d1*d3*eps*z ^ 11 + 2*b0Impl ^ 9*b1Impl*b3Impl*d1*d3*z ^ 16 + 2*b0Impl ^ 9*b1Impl*b3Impl*d1*d3 -
    b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2*eps*z ^ 11 -
    b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2*z ^ 16 - b0Impl ^ 9*b3Impl ^ 2*d1 ^ 2 - 8*b0Impl ^ 8*b1Impl ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*b0Impl ^ 8*b1Impl ^ 2*d3 ^ 2*e*z ^ 11 + 16*b0Impl ^ 8*b1Impl*b3Impl*d1*d3*e*eps*z ^ 6 +
    16*b0Impl ^ 8*b1Impl*b3Impl*d1*d3*e*z ^ 11 - 2*b0Impl ^ 8*b1Impl*d3*eps*prodEqMul*z ^ 7 + 2*b0Impl ^ 8*b1Impl*d3*prodEqMul*z ^ 20 -
    2*b0Impl ^ 8*b1Impl*d3*prodEqMul*z ^ 12 - 8*b0Impl ^ 8*b3Impl ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*b0Impl ^ 8*b3Impl ^ 2*d1 ^ 2*e*z ^ 11 + 2*b0Impl ^ 8*b3Impl*d1*eps*prodEqMul*z ^ 7 - 2*b0Impl ^ 8*b3Impl*d1*prodEqMul*z ^ 20 +
    2*b0Impl ^ 8*b3Impl*d1*prodEqMul*z ^ 12 - 16*b0Impl ^ 7*b1Impl ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*b0Impl ^ 7*b1Impl*b3Impl*d1*d3*e ^ 2*z ^ 6 - 8*b0Impl ^ 7*b1Impl*d3*e*prodEqMul*z ^ 7 -
    16*b0Impl ^ 7*b3Impl ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*b0Impl ^ 7*b3Impl*d1*e*prodEqMul*z ^ 7 + b0Impl ^ 7*prodEqMul ^ 2*z ^ 16 -
    b0Impl ^ 7*prodEqMul ^ 2*z ^ 8 + b0Impl*b1Impl ^ 10*d3 ^ 2*z ^ 16 - b0Impl*b1Impl ^ 10*d3 ^ 2*z ^ 8 + b0Impl*b1Impl ^ 10*d3 ^ 2
    - 2*b0Impl*b1Impl ^ 9*b3Impl*d1*d3*z ^ 16 + 2*b0Impl*b1Impl ^ 9*b3Impl*d1*d3*z ^ 8 - 2*b0Impl*b1Impl ^ 9*b3Impl*d1*d3 +
    b0Impl*b1Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 16 - b0Impl*b1Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 8 + b0Impl*b1Impl ^ 8*b3Impl ^ 2*d1 ^ 2 +
    b0Impl*b1Impl ^ 2*b2Impl ^ 8*d3 ^ 2 - b0Impl*b1Impl*b2Impl ^ 8*b3Impl*d1*d3*z ^ 16 + b0Impl*b1Impl*b2Impl ^ 8*b3Impl*d1*d3*z ^ 8 -
    2*b0Impl*b1Impl*b2Impl ^ 8*b3Impl*d1*d3 + b0Impl*b2Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 16 - b0Impl*b2Impl ^ 8*b3Impl ^ 2*d1 ^ 2*z ^ 8 +
    b0Impl*b2Impl ^ 8*b3Impl ^ 2*d1 ^ 2 + b1Impl ^ 2*b2Impl ^ 8*b3Impl*d0*d3*z ^ 16 - b1Impl ^ 2*b2Impl ^ 8*b3Impl*d0*d3*z ^ 8 -
    b1Impl*b2Impl ^ 8*b3Impl ^ 2*d0*d1*z ^ 16 + b1Impl*b2Impl ^ 8*b3Impl ^ 2*d0*d1*z ^ 8)) * hz +
    (-b0Impl*z*(b1Impl*d3 - b3Impl*d1) ^ 2) * hE

theorem mulBoundInProof_443 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem epsLePow_2 {F : Type} [Field F] (w : Valuation F Γ) {z b1Impl b2Impl p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w b1Impl ≤ n) (hb2 : w b2Impl ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * b2Impl * p * m0) - b1Impl * b2Impl * p * q)) - z * (((b2Impl * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * b2Impl * p) + (b2Impl * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have hzkImpl : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (b2Impl * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((b2Impl * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := mulBoundInProof_443 w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * b2Impl * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, hzkImpl, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * b2Impl * p) + (b2Impl * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, hzkImpl, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, hzkImpl, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := mulBoundInProof_443 w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem epsLePow {F : Type} [Field F] (w : Valuation F Γ)
    {z b0Impl b1Impl b2Impl b3Impl p r prodEqMul eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w b0Impl ≤ n) (h1 : w b1Impl ≤ n)
    (hb2 : w b2Impl ≤ n) (h3 : w b3Impl ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w prodEqMul ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * b0Impl ^ 8 * p * prodEqMul - (b0Impl ^ 8 - b1Impl ^ 8) * b0Impl * p ^ 2 -
      b2Impl ^ 8 * b3Impl * r * p)) - z * b0Impl ^ 7 * (-((b0Impl * eps + 4 * e) * p) * (2 * (-z * (prodEqMul +
      z ^ 4 * b0Impl * p)) + -((b0Impl * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have hzkImpl : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have hAevalEqPow : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hrrImpl : w (b0Impl * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((b0Impl * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := mulBoundInProof_443 w hrrImpl hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (prodEqMul + z ^ 4 * b0Impl * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, hzkImpl, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (prodEqMul + z ^ 4 * b0Impl * p)) + -((b0Impl * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, hzkImpl, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, hzkImpl, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (hAevalEqPow 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (b0Impl ^ 8 - b1Impl ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hAevalEqPow 8 h0) (hAevalEqPow 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hAevalEqPow 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (hAevalEqPow 7 h0) (mulBoundInProof_443 w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem equivPermIdentity_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    (w (b 0) = maxCoordinateValuation w b → w (equivPerm_6 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
      w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hZBound_5 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hzvImpl : w (algebraMap K F z) = 1 := oneIdentity_198 w hZBound_5
  have hz0Impl : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at hzvImpl; exact zero_ne_one hzvImpl
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ maxCoordinateValuation w b := leSupMemUnivLe_20 w b
  have hP : ∀ i j, w (coordinateWronskian D b i j) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 2 := fun i j =>
    le_trans (powBoundInProof_1341 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3 := fun k =>
    le_trans (powBoundInProof_1155 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * maxCoordinateValuation w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [hzvImpl, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have hb0Impl : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : equivPerm_6 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * scaledDifferentialMinor D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [equivPerm_6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero hz0Impl hb0Impl)), algebraMapIdentity_567]
      simp only [coordinateWronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, algebraMapIdentity_388]
    have hB : equivPerm_6 D δ b * b 0 ^ 7 =
        scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold equivPerm_6 coordinateWronskian; exact div_mul_cancel₀ _ (pow_ne_zero 7 hb0Impl)
    have hidImpl := epsIdentity_2 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (scaledDifferentialMinor D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) hZBound_5
    have hY : equivPerm_6 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * equivPerm_6 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * coordinateWronskian D b 1 3 * scaledDifferentialMinor D δ b 0)
        - b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3) * (2 * (-(algebraMap K F z) * scaledDifferentialMinor D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * coordinateWronskian D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 hb0Impl)]
      refine mul_left_cancel₀ (pow_ne_zero 7 hz0Impl) ?_
      simp only [coordinateWronskian]
      linear_combination hA + hidImpl - algebraMap K F z ^ 18 * hB
    rw [hY]
    have hbdImpl := epsLePow_2 w hzvImpl (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = maxCoordinateValuation w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using powLeC_4 w (k := 1) hn e1 hbdImpl
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : equivPerm_8 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (scaledDifferentialMinor D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [equivPerm_8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero hz0Impl hb2)), algebraMapIdentity_418]
      simp only [coordinateWronskian, eighthPowerDifference, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, algebraMapIdentity_388]
    have hB : equivPerm_8 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold equivPerm_8 coordinateWronskian eighthPowerDifference; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have hidImpl := epsEqPow (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (scaledDifferentialMinor D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) hZBound_5 hE
    have hY : equivPerm_8 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * equivPerm_8 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * coordinateWronskian D b 1 3 * scaledDifferentialMinor D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * coordinateWronskian D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 * coordinateWronskian D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3) * (2 * (-(algebraMap K F z) * (scaledDifferentialMinor D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * coordinateWronskian D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * coordinateWronskian D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 hz0Impl) ?_
      simp only [coordinateWronskian]
      linear_combination hA + hidImpl - algebraMap K F z ^ 25 * hB
    rw [hY]
    have hbdImpl := epsLePow w hzvImpl (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = maxCoordinateValuation w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using powLeC_4 w (k := 1) hn e1 hbdImpl

theorem succAboveIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a y k = y (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem oneIdentity_309 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem univIdentity_58 {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem mulBoundInProof_313 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' hOneBound_37 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem mapMulOneMulEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    maxCoordinateValuation w c = maxCoordinateValuation w b ∧ maxWronskianRatio D w c = maxWronskianRatio D w b ∧ ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D b (σ i) (σ j)) := by
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D b (σ i) (σ j)) := by
    intro i j
    have : coordinateWronskian D c i j = u i * u j * coordinateWronskian D b (σ i) (σ j) := by simp only [coordinateWronskian, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : maxCoordinateValuation w c = maxCoordinateValuation w b := by
    unfold maxCoordinateValuation
    exact univIdentity_58 _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, hplImpl⟩
  unfold maxWronskianRatio
  rw [hnA]
  congr 1
  exact univIdentity_58 _ _ (Equiv.prodCongr σ σ) fun q => hplImpl q.1 q.2

theorem maxBound_191 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : maxCoordinateValuation w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (hkeyImpl : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      deletedCoordinateMinor D c (fun i => u i * δ (b (σ i))) k = v * deletedCoordinateMinor D b (δ ∘ b) k') :
    maxScaledMinorRatio D w δ c ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) := by
  obtain ⟨hnA, -, hplImpl⟩ := mapMulOneMulEq_10 D w b c u σ hu hD hc
  have hN2 : maxCoordinateValuation w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hPowBound_4 : maxCoordinateValuation w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have hPowEqBy_113 : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    intro i j
    rw [hplImpl, maxWronskianRatio, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have hbiImpl : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hPowEqBy_254 : ∀ k', w (scaledDifferentialMinor D δ b k') ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := by
    intro k'
    have : scaledMinorValuationRatio D w δ b k' ≤ maxScaledMinorRatio D w δ b := Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k')
    calc w (scaledDifferentialMinor D δ b k') = scaledMinorValuationRatio D w δ b k' * maxCoordinateValuation w b ^ 3 := by rw [scaledMinorValuationRatio, div_mul_cancel₀ _ hPowBound_4]
      _ ≤ _ := mul_le_mul_left this _
  unfold maxScaledMinorRatio
  refine Finset.sup_le fun k _ => ?_
  rw [scaledMinorValuationRatio, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : scaledDifferentialMinor D δ c k = 4 * deletedCoordinateMinor D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * coordinateWronskian D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * coordinateWronskian D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * coordinateWronskian D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaledDifferentialMinor, succAboveIdentity_6, Function.comp_apply]
    ring
  obtain ⟨k', v, hvImpl, hk'⟩ := hkeyImpl k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * deletedCoordinateMinor D b (δ ∘ b) k') = v * scaledDifferentialMinor D δ b k' by rw [scaledDifferentialMinor]; ring,
      map_mul, hvImpl, one_mul]
    exact (hPowEqBy_254 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have htermImpl : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * coordinateWronskian D c j l) ≤
        max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) * maxCoordinateValuation w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (coordinateWronskian D c j l)
            ≤ maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) := mul_le_mul' ((ht i).trans (hbiImpl _)) (hPowEqBy_113 j l)
        _ = maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (htermImpl _ _ _) (htermImpl _ _ _)) (htermImpl _ _ _)

theorem algebraMapIdentity_371 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    maxWronskianRatio D w (evalEqZero_3 (algebraMap K F z) 2 b) = maxWronskianRatio D w b ∧ maxScaledMinorRatio D w δ (evalEqZero_3 (algebraMap K F z) 2 b) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ∧
    maxWronskianRatio D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = maxWronskianRatio D w b ∧ maxScaledMinorRatio D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) := by
  have hAlgebraMapEqMapPow_3 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := oneIdentity_309 w _ hAlgebraMapEqMapPow_3
  have aevalMvPolynomial_21 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have hdd := mulBoundInProof_313 w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [aevalMvPolynomial_21]
  have hD2Impl : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [aevalMvPolynomial_21]
  have hc1 : ∀ i, evalEqZero_3 (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]
  have hc2Impl : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, hPowIdentity_208, -⟩ := mapMulOneMulEq_10 D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, hPowEqPowPos_14, -⟩ := mapMulOneMulEq_10 D w b _ _ _ hu2 hD2Impl hc2Impl
  refine ⟨hPowIdentity_208, ?_, hPowEqPowPos_14, ?_⟩
  · refine maxBound_191 D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using hdd _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian, evalEqZero_3, aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine maxBound_191 D w δ b _ _ _ hn hu2 hD2Impl hc2Impl ?_ ?_
    · intro i; rw [hc2Impl]; fin_cases i <;> simp <;> simpa using hdd _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [succAboveIdentity_6, coordinateWronskian,  aevalMvPolynomial_21, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem univIdentity_60 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem unfoldUnivIdentityEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (scaledDifferentialMinor D δ b k) = w (scaledDifferentialMinor D δ c (σ k))) :
    maxCoordinateValuation w b = maxCoordinateValuation w c ∧ maxWronskianRatio D w b = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ b = maxScaledMinorRatio D w δ c := by
  have hn : maxCoordinateValuation w b = maxCoordinateValuation w c := by
    unfold maxCoordinateValuation
    simp only [hb]
    exact univIdentity_60 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hn]
    congr 1
    simp only [coordinateWronskian, hb]
    exact univIdentity_60 (σ.prodCongr σ) (fun q => w (coordinateWronskian D c q.1 q.2))
  · unfold maxScaledMinorRatio scaledMinorValuationRatio
    simp only [hm, hn]
    exact univIdentity_60 σ (fun k => w (scaledDifferentialMinor D δ c k) / maxCoordinateValuation w c ^ 3)

theorem epsEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : deletedCoordinateMinor D b (δ ∘ b) k = deletedCoordinateMinor D c (δ ∘ c) l ∨ deletedCoordinateMinor D b (δ ∘ b) k = -deletedCoordinateMinor D c (δ ∘ c) l) :
    w (scaledDifferentialMinor D δ b k) = w (scaledDifferentialMinor D δ c l) := by
  rcases h with h | h <;> simp [scaledDifferentialMinor, h]

theorem epsEqEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, deletedCoordinateMinor D b (δ ∘ b) k = deletedCoordinateMinor D c (δ ∘ c) (σ k) ∨
      deletedCoordinateMinor D b (δ ∘ b) k = -deletedCoordinateMinor D c (δ ∘ c) (σ k)) :
    maxCoordinateValuation w b = maxCoordinateValuation w c ∧ maxWronskianRatio D w b = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ b = maxScaledMinorRatio D w δ c :=
  unfoldUnivIdentityEq_3 D w δ b c σ hb fun k => epsEq_2 D w δ b c k (σ k) (hm k)

theorem finCasesMatrixEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (equivPermLam k c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (equivPermLam k c) = maxScaledMinorRatio D w δ c) ∧
    maxCoordinateValuation w (epsInProof_11 c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (epsInProof_11 c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (epsInProof_11 c) = maxScaledMinorRatio D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [equivPermLam]
    · refine epsEqEq_2 D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
        | (right; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
    · refine epsEqEq_2 D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
    · refine epsEqEq_2 D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
        | (right; simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
  · refine epsEqEq_2 D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [deletedCoordinateMinor, Matrix.det_fin_three, epsInProof_11, Fin.succAbove] <;> ring1)
      | (right; simp [deletedCoordinateMinor, Matrix.det_fin_three, epsInProof_11, Fin.succAbove] <;> ring1)

theorem bIdentity_42 {F : Type} (b : Fin 4 → F) : epsInProof_11 (epsInProof_11 b) = b := by
  funext i; fin_cases i <;> rfl

theorem powIdentity_862 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    epsInProof_11 b 0 ^ 8 + epsInProof_11 b 3 ^ 8 =
      epsInProof_11 b 1 ^ 8 + epsInProof_11 b 2 ^ 8 := by
  simp only [epsInProof_11]; simp; linear_combination hE


theorem equivPermMax_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = maxCoordinateValuation w b) :
    EquivPermCondition_11 D w δ b 1 (equivPerm_51 D w δ b) (maxCoordinateValuation w b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    EquivPermCondition_11 D w δ (epsInProof_11 b) 1 (equivPerm_51 D w δ b) (maxCoordinateValuation w b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (finCasesMatrixEq_2 D w δ b).2
  have hn : maxCoordinateValuation w b ≠ 0 := by
    intro h
    have k := leSupMemUnivLe_20 w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have hEImpl := powIdentity_862 b hE
  have hEps_3 : w (b 0) = maxCoordinateValuation w b → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ b - equivPerm_6 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact equivPermLeMax_13 hR D w δ hw hap b hE hn h0 h2
  have hEps_18 : w (b 0) = maxCoordinateValuation w b → w (b 1) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ (epsInProof_11 b) - equivPerm_6 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
    intro h0 h1
    have k := equivPermLeMax_13 hR D w δ hw hap (epsInProof_11 b) hEImpl (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, equivPermIdentity_54, Valuation.map_sub_swap] at k
    exact k
  have hEps_10 : w (b 1) = maxCoordinateValuation w b → w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ (epsInProof_11 b) - equivPerm_8 D δ b) * maxCoordinateValuation w b ≤
        w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 :=
    fun h1 h2 => equivPermLeMax_2 hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold EquivPermCondition_11 equivPerm_51
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = epsInProof_11 b from rfl, hnA,
    equivPermIdentity_54, bIdentity_42]
  simp only [one_mul]
  by_cases h0 : w (b 0) = maxCoordinateValuation w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => hEps_3 h0 h2, fun h1 => hEps_18 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => hEps_18 h0 h1, fun h2 => hEps_3 h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = maxCoordinateValuation w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => hEps_10 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => hEps_10 h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem mulLeC_10 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine mulLeC_3 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem mulLeC_4 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine mulLeC_3 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem equivPermMax (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = maxCoordinateValuation w b)
    (hEcImpl : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : maxCoordinateValuation w c = maxCoordinateValuation w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ≤ max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b))
    (hA : w (b 0) = maxCoordinateValuation w b →
      w (equivPerm_6 D δ c - u * equivPerm_6 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2)
    (hB : w (b 2) = maxCoordinateValuation w b →
      w (equivPerm_8 D δ c - u * equivPerm_8 D δ b) * maxCoordinateValuation w b ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) :
    EquivPermCondition_11 D w δ c u (equivPerm_51 D w δ b) (maxCoordinateValuation w b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hn : maxCoordinateValuation w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ leSupMemUnivLe_20 w b 0) zero_le'))
  have isPreconnectedInProof_12 : w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 ≤ w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, constantZeroNumberField, hsj⟩ := finCasesMatrixEq_2 D w δ c
  have s0 : epsInProof_11 c 0 = c 0 := by simp [epsInProof_11]
  have s2 : epsInProof_11 c 2 = c 1 := by simp [epsInProof_11]
  have submoduleSpanInProof_53 : epsInProof_11 c 0 ^ 8 + epsInProof_11 c 3 ^ 8 =
      epsInProof_11 c 1 ^ 8 + epsInProof_11 c 2 ^ 8 := by
    simp only [epsInProof_11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hEcImpl
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : equivPerm_51 D w δ b = equivPerm_6 D δ b := by unfold equivPerm_51; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = maxCoordinateValuation w b
    · have hF : equivPerm_51 D w δ b = equivPerm_6 D δ b := by unfold equivPerm_51; rw [if_pos h0]
      rw [hF]
      refine mulLeC_10 w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact equivPermLeMax_13 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : equivPerm_51 D w δ b = equivPerm_8 D δ b := by unfold equivPerm_51; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = maxCoordinateValuation w b
    · have hF : equivPerm_51 D w δ b = equivPerm_6 D δ b := by unfold equivPerm_51; rw [if_pos h0]
      rw [hF]
      have k := equivPermLeMax_13 hR D w δ hw hap                (epsInProof_11 c) submoduleSpanInProof_53
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [equivPermIdentity_54, hsn, constantZeroNumberField, hsj, hnc]             at k
      refine mulLeC_4 w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k isPreconnectedInProof_12
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = maxCoordinateValuation w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : equivPerm_51 D w δ b = equivPerm_8 D δ b := by unfold equivPerm_51; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := equivPermLeMax_2 hR D w δ hw hap c hEcImpl (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact mulLeC_4 w (le_trans k isPreconnectedInProof_12) (hB h2)

theorem algebraMapEquivPerm (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = maxCoordinateValuation w b) :
    EquivPermCondition_11 D w δ (evalEqZero_3 (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (equivPerm_51 D w δ b) (maxCoordinateValuation w b)
      (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) ∧
    EquivPermCondition_11 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (equivPerm_51 D w δ b) (maxCoordinateValuation w b)
      (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := oneIdentity_198 w hζ
  have hValueNonneg_2 : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : maxCoordinateValuation w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ leSupMemUnivLe_20 w b 0) zero_le'))
  have hPowIdentity_10 : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have hAlgebraMapEqMapPow_4 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, hD2Impl⟩ := equivPermIdentity_50 D w δ hw hap z hz hk b hn
  obtain ⟨hE1, hE2Impl⟩ := equivPermIdentity_31 D w δ hw hap z hz hk b hn
  obtain ⟨hF1Impl, hMap_2, hmapSpan, frameCondition_2⟩ := algebraMapIdentity_371 D w δ hw hap z hz hk b hn
  refine ⟨equivPermMax hR D w δ hw hap b _ _ hPowIdentity_10 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [hF1Impl]; exact max_le (le_max_left _ _) hMap_2) hD1 (hD2Impl hE),
    equivPermMax hR D w δ hw hap b _ _ hAlgebraMapEqMapPow_4 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [hmapSpan]; exact max_le (le_max_left _ _) frameCondition_2) hE1 (hE2Impl hE)⟩
  · simp only [evalEqZero_3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [evalEqZero_3] using hb 0
  · simp [maxCoordinateValuation, univEqMax_6, evalEqZero_3, hw1, max_comm, max_left_comm]
  · simp [evalEqZero_3]
  · simp [evalEqZero_3, hw1]
  · simp [evalEqZero_3]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero hValueNonneg_2 (hb 0)
  · simp [maxCoordinateValuation, univEqMax_6, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem analyticAtLtOfLeOfNeEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ maxCoordinateValuation w c)
    (h2 : w (c 2) ≠ maxCoordinateValuation w c) : w (c 1) = maxCoordinateValuation w c := by
  by_contra h1
  have analyticAtInProof := lt_of_le_of_ne (leSupMemUnivLe_20 w c 0) h0
  have l1 := lt_of_le_of_ne (leSupMemUnivLe_20 w c 1) h1
  have l2Impl := lt_of_le_of_ne (leSupMemUnivLe_20 w c 2) h2
  have expLeNorm : ¬ w (c 3) < maxCoordinateValuation w c := fun expLeNorm => by
    have e : maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      univEqMax_6 (b := fun i => w (c i))
    have h : maxCoordinateValuation w c < maxCoordinateValuation w c := by
      calc maxCoordinateValuation w c = _ := e
        _ < maxCoordinateValuation w c := max_lt (max_lt analyticAtInProof l1) (max_lt l2Impl expLeNorm)
    exact lt_irrefl _ h
  have h3 := le_antisymm (leSupMemUnivLe_20 w c 3) (not_lt.mp expLeNorm)
  have hlt : w (c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e3Impl : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [e3Impl]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ l2Impl zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ analyticAtInProof zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem mulLeB_5 {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact mulLeC_3 w (by rwa [Valuation.map_sub_swap]) hX

theorem powBoundInProof_1681 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (mapMulMulLeOfLeOneLeftLe w hw) (pow_le_pow_left' h 2)

theorem mulEqDerivative_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.finsuppStrictBound u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (hn0Impl : maxCoordinateValuation S.finsuppStrictBound c = maxCoordinateValuation S.finsuppStrictBound a) (hnd : ∀ d, maxCoordinateValuation (S.w d) c = maxCoordinateValuation (S.w d) a)
    (hT : max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a))
    (hW : EquivPermCondition_11 D S.finsuppStrictBound S.δ0 c u (equivPerm_51 D S.finsuppStrictBound S.δ0 b) (maxCoordinateValuation S.finsuppStrictBound a)
      (S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * maxCoordinateValuation (S.w d) a = derivativeInProof_2 D (S.w d) (S.δ d) c ∧
      S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 b - H) * maxCoordinateValuation S.finsuppStrictBound a ≤ S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 := by
  have hw : S.finsuppStrictBound 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    intro h
    have h' := leSupMemUnivLe_20 S.finsuppStrictBound c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.finsuppStrictBound (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have hTT := powBoundInProof_1681 S.finsuppStrictBound hw hT
  refine ⟨u⁻¹ * equivPerm_51 D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [derivativeEqEquivPerm, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = maxCoordinateValuation (S.w d) c
  · have e : equivPerm_51 D (S.w d) (S.δ d) c = equivPerm_6 D (S.δ d) c := by unfold equivPerm_51; rw [if_pos h0]
    have m0 := leAntisymmSupLeEq_18 S c d 0 h0
    rw [e]
    refine mulLeB_5 S.finsuppStrictBound hu0 (hA m0) ?_
    have h := equivPermLeMax D S.finsuppStrictBound S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [hn0Impl] at h
    exact le_trans h hTT
  by_cases h2 : S.w d (c 2) = maxCoordinateValuation (S.w d) c
  · have e : equivPerm_51 D (S.w d) (S.δ d) c = equivPerm_8 D (S.δ d) c := by
      unfold equivPerm_51; rw [if_neg h0, if_pos h2]
    have prodEqMul := leAntisymmSupLeEq_18 S c d 2 h2
    rw [e]
    refine mulLeB_5 S.finsuppStrictBound hu0 (hB prodEqMul) ?_
    have h := equivPermLeMax_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ c hw hnc (hφ' c) prodEqMul
    rw [hn0Impl] at h
    exact le_trans h hTT
  have h1 := analyticAtLtOfLeOfNeEq (S.w d) c hE h0 h2
  have e : equivPerm_51 D (S.w d) (S.δ d) c = equivPerm_8 D (S.δ d) (epsInProof_11 c) := by
    unfold equivPerm_51; rw [if_neg h0, if_neg h2]; rfl
  have m1 := leAntisymmSupLeEq_18 S c d 1 h1
  rw [e]
  refine mulLeB_5 S.finsuppStrictBound hu0 (hC m1) ?_
  obtain ⟨-, hSurjectiveEqSwap, hEps_30, hEps_26⟩ := finCasesMatrixEq_2 D S.finsuppStrictBound S.δ0 c
  have hEpsDistinct : maxCoordinateValuation S.finsuppStrictBound (epsInProof_11 c) ≠ 0 := by rw [hSurjectiveEqSwap]; exact hnc
  have complexInProof_21 : S.finsuppStrictBound (epsInProof_11 c 2) = maxCoordinateValuation S.finsuppStrictBound (epsInProof_11 c) := by rw [hSurjectiveEqSwap]; exact m1
  have h := equivPermLeMax_3 D S.finsuppStrictBound S.δ0 (S.δ d) φ (epsInProof_11 c) hw hEpsDistinct
    (hφ' (epsInProof_11 c)) complexInProof_21
  rw [hSurjectiveEqSwap, hEps_30, hEps_26, hn0Impl] at h
  exact le_trans h hTT

theorem mvPolynomialIdentity_418 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (mvPolynomialInProof : Fin 4) :
    (∃ k, equivPermLam k (subMemSubmodule a ζ (0, s)) = equivPermLam mvPolynomialInProof a) ∧
    (∃ k, equivPermLam k (subMemSubmodule a ζ (1, s)) = epsInProof_11 (equivPermLam mvPolynomialInProof a)) ∧
    ∃ k, equivPermLam k (subMemSubmodule a ζ (2, s)) = evalEqZero_3 ζ 2 (equivPermLam mvPolynomialInProof a) ∨
      equivPermLam k (subMemSubmodule a ζ (2, s)) = ![ζ * equivPermLam mvPolynomialInProof a 0, equivPermLam mvPolynomialInProof a 3, ζ * equivPermLam mvPolynomialInProof a 2, equivPermLam mvPolynomialInProof a 1] := by
  cases s <;> fin_cases mvPolynomialInProof
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, epsInProof_11]

theorem injectiveIdentity_19 {F : Type} (a : Fin 4 → F) (mvPolynomialInProof : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, equivPermLam mvPolynomialInProof a i = a (π i) := by
  fin_cases mvPolynomialInProof
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem algebraMapEqValuation_2 (hR : ValuationSubmonoidCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (h3 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (q : Fin 3 × Bool) (mvPolynomialInProof : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = equivPermLam k (subMemSubmodule a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, maxCoordinateValuation v c = maxCoordinateValuation v a) ∧
      max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ∧
      EquivPermCondition_11 D S.finsuppStrictBound S.δ0 c (algebraMap K F z ^ m) (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a)) (maxCoordinateValuation S.finsuppStrictBound a)
        (S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValueNonneg_2 : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  obtain ⟨π, hπi, hπ⟩ := injectiveIdentity_19 a mvPolynomialInProof
  set b := equivPermLam mvPolynomialInProof a with hBEqMatrix
  have hEMembership : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases mvPolynomialInProof <;> simp [hBEqMatrix, equivPermLam, existsFrameFlat] <;>
      first | linear_combination this | linear_combination -this
  have hb0Impl : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := finCasesMatrixEq_2 D S.finsuppStrictBound S.δ0 a
  obtain ⟨hnb, getDInProof_2, hjb⟩ := hG.1 mvPolynomialInProof
  have hMvPolynomialIdentity_130 : ∀ v : Valuation F Γ, maxCoordinateValuation v b = maxCoordinateValuation v a := fun v => finCasesMaxCommEq v a mvPolynomialInProof
  have coeffInProof_53 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (b i)) (S.finsuppStrictBound (b j)) = maxCoordinateValuation S.finsuppStrictBound b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by
    intro h0
    have h1 : S.finsuppStrictBound (b 0) ≤ maxCoordinateValuation S.finsuppStrictBound b :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact hb0Impl 0 h1
  have hEqInProof_35 : max (maxWronskianRatio D S.finsuppStrictBound b) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 b) = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    rw [getDInProof_2, hjb]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨k1Impl, hk1Impl⟩, ⟨k2Impl, hk2Impl⟩, ⟨k3, hk3⟩⟩ := mvPolynomialIdentity_418 (algebraMap K F z) a s mvPolynomialInProof
  fin_cases i
  ·
    have hH := (equivPermMax_2 hR D S.finsuppStrictBound S.δ0 hw hap b hEMembership hb0Impl coeffInProof_53).1
    refine ⟨b, 0, ⟨k1Impl, hk1Impl.symm⟩, hEMembership, hb0Impl, hMvPolynomialIdentity_130, le_of_eq hEqInProof_35, ?_⟩
    rw [pow_zero, ← hnb, ← hEqInProof_35]
    exact hH
  ·
    have hH := (equivPermMax_2 hR D S.finsuppStrictBound S.δ0 hw hap b hEMembership hb0Impl coeffInProof_53).2
    have hG' := finCasesMatrixEq_2 D S.finsuppStrictBound S.δ0 b
    refine ⟨epsInProof_11 b, 0, ⟨k2Impl, hk2Impl.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [epsInProof_11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination hEMembership
    · intro i; fin_cases i <;> simp [epsInProof_11, hb0Impl]
    · intro v; rw [(finCasesMatrixEq_2 D v S.δ0 b).2.1, hMvPolynomialIdentity_130]
    · rw [hG'.2.2.1, hG'.2.2.2, hEqInProof_35]
    · rw [pow_zero, ← hnb, ← hEqInProof_35]
      exact hH
  ·
    have hk := algebraMapBound_43 hR S.finsuppStrictBound S.δ0 hw hap z hz
    have hI := algebraMapEquivPerm hR D S.finsuppStrictBound S.δ0 hw hap z hz hk b hEMembership hb0Impl coeffInProof_53
    have hF := algebraMapIdentity_371 D S.finsuppStrictBound S.δ0 hw hap z hz hk b hn
    rcases hk3 with hk3 | hk3
    · refine ⟨evalEqZero_3 (algebraMap K F z) 2 b, 4, ⟨k3, hk3.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [evalEqZero_3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + hEMembership
      · intro i; fin_cases i <;> simp [evalEqZero_3, hb0Impl, hValueNonneg_2]
      · intro v
        rw [← hMvPolynomialIdentity_130 v]
        simp [evalEqZero_3, maxCoordinateValuation, univEqMax_6, oneIdentity_198 v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← hEqInProof_35]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← hEqInProof_35]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨k3, hk3.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - hEMembership
      · intro i; fin_cases i <;> simp [hb0Impl, hValueNonneg_2]
      · intro v
        rw [← hMvPolynomialIdentity_130 v]
        simp [maxCoordinateValuation, univEqMax_6, oneIdentity_198 v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← hEqInProof_35]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← hEqInProof_35]; exact hI.2

theorem powEqAlgebraMap_9 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X)
    (hbig : S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (algebraMapInProof_186 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := maxIdentity_160 S.finsuppStrictBound a hs.ne z hz algebraMapInProof_186
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := univSupEqDerivative D S.finsuppStrictBound S.δ0 a
  have hg0 : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a)) * maxCoordinateValuation S.finsuppStrictBound a = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
    rw [residueEqZero_2, hk0Impl, derivativeEqEquivPerm, finCasesMaxCommEq, mul_comm]
  refine ⟨equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have isometryInProof_8 := maxLeX_2 S a _ X hB hno algebraMapInProof_186
  refine eRealLeDeg S a (fun d => max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := algebraMapEqUnivSup_2 hC hT K F D S a z hz hs hno algebraMapInProof_186 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, hValuationLeOne, hT', hW⟩ := algebraMapEqValuation_2 hR K F D S a z hz hs h3 q mvPolynomialInProof
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, oneIdentity_198 v hζ, one_pow]
  obtain ⟨H, expInProof_149, hH2⟩ := mulEqDerivative_3 S a (equivPermLam mvPolynomialInProof a) _ _ (hu _) (fun _ => hu _) hE hc (hValuationLeOne _)
    (fun _ => hValuationLeOne _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, expInProof_149, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold univSup_4
    exact Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k (subMemSubmodule a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a) - H) * maxCoordinateValuation S.finsuppStrictBound a <
        S.finsuppStrictBound (equivPerm_51 D S.finsuppStrictBound S.δ0 (equivPermLam mvPolynomialInProof a)) * maxCoordinateValuation S.finsuppStrictBound a :=
      calc _ ≤ _ := hH2
        _ ≤ S.finsuppStrictBound 2 * X := mul_le_mul' le_rfl isometryInProof_8
        _ < _ := by rw [hg0]; exact hbig
    exact lt_of_mul_lt_mul_right' h1

theorem natDegreeIdentity : ValuationSubmonoidCondition → Choice → ForAllDataValCondition → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → SubMatrixRelEqCases D a → NumberFieldFinrankCondition_5 S a (algebraMap K F z) X →
    S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) →
    (∀ d, padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.finsuppStrictBound g * maxCoordinateValuation S.finsuppStrictBound a ^ k = padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * maxCoordinateValuation (S.w d) a ^ k ≤ max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB hbig hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases hR0Impl : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := hR0Impl
    have residueEqZero_2 := ((hC K F D S.finsuppStrictBound S.δ0 a _ S.small S.subgroupEquivIdentity hζ hs q).2 hq).2.1
    by_cases algebraMapInProof_156 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [maxNonnegativeNonnegative, if_pos algebraMapInProof_156] at residueEqZero_2
      exact powEqAlgebraMap_22 hR hC hT K F D S a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2
    · rw [maxNonnegativeNonnegative, if_neg algebraMapInProof_156] at residueEqZero_2
      exact powEqAlgebraMap_8 hR hC hT K F D S a z X hz hs hB hbig hmax q hq algebraMapInProof_156 residueEqZero_2
  · by_cases h2 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
    · have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) h2.choose) := by
        rw [padicIntIffValuation, dif_neg hR0Impl, dif_pos h2]
      exact powEqAlgebraMap_23 hR hC hT K F D S a z X hz hs hB hbig hmax hR0Impl h2.choose h2.choose_spec residueEqZero_2
    · have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
        rw [padicIntIffValuation, dif_neg hR0Impl, dif_neg h2]
      exact powEqAlgebraMap_9 hR hC hT K F D S a z X hz hs hB hbig hmax hR0Impl h2 residueEqZero_2

end submoduleInProof_372

theorem submoduleInProof_372 : submoduleInProof_22 ForAllDataCondition_5 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB hbig hmax
  obtain ⟨g, k, hk, hg, hd⟩ := submoduleInProof_372.natDegreeIdentity hR hC hT K F D S a z X hz hs hB hbig hmax
  have subgroupZMod_3 : primrecSucc (S.finsuppStrictBound 2 * X) = 0 := by
    have h2 : primrecSucc (S.finsuppStrictBound 2) = 0 := S.hPrimrecSuccEqZero 2
    have hX : primrecSucc X = 0 := hB.2.1
    by_cases h : S.finsuppStrictBound 2 = 0
    · simp [h, primrecSucc]
    · have hm : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold primrecSucc at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at hbig hmax ⊢
  exact submoduleInProof_372.powIdentity_530 S a hs.ne _ _ g k hk subgroupZMod_3 hbig hmax hd

end ArithmeticImpl.FourTermEighthPowers
