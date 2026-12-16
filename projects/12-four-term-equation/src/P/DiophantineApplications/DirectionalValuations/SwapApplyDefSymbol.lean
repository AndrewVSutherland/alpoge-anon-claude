import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace SymbolDirectionBound

theorem addLeMax_52 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    isUnitIffEval w u (x + y) ≤ max (isUnitIffEval w u x) (isUnitIffEval w u y) := by
  have key : ∀ a b : F, w a ≤ w b → isUnitIffEval w u a ≤ isUnitIffEval w u b := by
    intro a b h
    simp only [isUnitIffEval, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def toFunToLex_3 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem toLexIdentity_4 (x : ℝ ×ₗ ℤ) : toFunToLex_3 x = toLex ((ofLex x).1, 0) := rfl

def withZeroMap_6 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_3)

theorem monotoneInProof_54 : Monotone withZeroMap_6 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [withZeroMap_6, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show toFunToLex_3 (Multiplicative.toAdd a) ≤ toFunToLex_3 (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [toLexIdentity_4, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem yIdentity_80 (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc y = 0) :
    withZeroMap_6 x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [withZeroMap_6, WithZero.map'_coe, WithZero.coe_inj]
      simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (toFunToLex_3 (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [toLexIdentity_4, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem yIdentitySizeEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : withZeroMap_6 (S.w d g) = S.finsuppStrictBound g :=
  yIdentity_80 _ _ (by simp) (S.size d g) (S.hPrimrecSuccEqZero g)

theorem monotoneMonotoneMap {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : CondSuccCondition D S.finsuppStrictBound v → CondSuccCondition D (S.w d) v := by
  have hvImpl : ∀ g, withZeroMap_6 (S.w d g) = S.finsuppStrictBound g := yIdentitySizeEq S d
  have hm : Monotone withZeroMap_6 := monotoneInProof_54
  have hA : withZeroMap_6 (maxCoordinateValuation (S.w d) v) = maxCoordinateValuation S.finsuppStrictBound v := by
    unfold maxCoordinateValuation
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hvImpl]
  have hp : ∀ i j, withZeroMap_6 (Arithmetic.LevelSeven.pp D (S.w d) v i j) =
      Arithmetic.LevelSeven.pp D S.finsuppStrictBound v i j := by
    intro i j
    simp only [Arithmetic.LevelSeven.pp, map_div₀, map_pow, hvImpl, hA]
  have he : withZeroMap_6 (Arithmetic.LevelSeven.maxWronskianRatio D (S.w d) v) = Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound v := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : withZeroMap_6 (Arithmetic.LevelSeven.pairedWronskianRatio D (S.w d) v) = Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound v := by
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, hm.map_max, hp]
  have lt : ∀ a b : Γ, withZeroMap_6 a < withZeroMap_6 b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [hvImpl, hvImpl]; exact h2
  · rw [hvImpl, hvImpl]; exact h3

theorem ofLexIdentity_8 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ logLeNatAbs γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      primrecSucc γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [logLeNatAbs, WithZero.coe_ne_zero]
  · simp [primrecSucc, WithZero.coe_ne_zero]

theorem withZeroCoeLeCoeLe_2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : logLeNatAbs γ ≤ logLeNatAbs δ := by
  obtain ⟨x, rfl, hx, -⟩ := ofLexIdentity_8 γ hγ
  obtain ⟨y, rfl, hy, -⟩ := ofLexIdentity_8 δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem withZeroCoeLeCoeLe_3 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : logLeNatAbs γ ≤ logLeNatAbs δ)
    (hPrimrecSuccEqZero_15 : primrecSucc γ = 0) (hPrimrecSuccEqZero_13 : primrecSucc δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := ofLexIdentity_8 γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := ofLexIdentity_8 δ hδ
  rw [hx, hy] at h
  rw [hxo] at hPrimrecSuccEqZero_15
  rw [hyo] at hPrimrecSuccEqZero_13
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem leAntisymmLeSupEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = maxCoordinateValuation (S.w d) v → S.finsuppStrictBound (v i) = maxCoordinateValuation S.finsuppStrictBound v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.finsuppStrictBound (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ maxCoordinateValuation (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases hvj : v j = 0
    · simp [hvj]
    have hviImpl : v i ≠ 0 := by
      intro h0
      apply hvj
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr hvj
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr hviImpl
    have hl := withZeroCoeLeCoeLe_2 hdj hdi hj
    rw [S.size, S.size] at hl
    exact withZeroCoeLeCoeLe_3 ((S.finsuppStrictBound).ne_zero_iff.mpr hvj) ((S.finsuppStrictBound).ne_zero_iff.mpr hviImpl) hl
      (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)

theorem unfoldLeAntisymmEq_30 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem swapApplyDefEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, unfoldLeAntisymmEq_30, Function.comp]

theorem arithmeticIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ τ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [swapApplyDefEq_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [swapApplyDefEq_2] using this

theorem subringIdentityIdentity_200 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D x⁻¹ = -subringIdentity D x := by
  by_cases hx : x = 0
  · simp [subringIdentity, hx]
  · simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem unfoldInvDivEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], subringIdentityIdentity_200,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem swapIdentity_20 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem permSwapMap_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    NonnegativeMaxNonnegativeCondition D w (u ∘ τ) → NonnegativeMaxNonnegativeCondition D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with hMaxSqrtEqMax
  have hρ : toFunInvFun i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [toFunInvFun, ρ]
  have kInProof : ρ 0 = 0 := by
    simp only [hMaxSqrtEqMax, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have hNeInProof : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := kInProof ▸ hNeInProof 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, arithmeticIdentity_11] at hi
  have e1 : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, swapApplyDefEq_2, kInProof]
  have e2 : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : toFunInvFun j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, swapApplyDefEq_2, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have e3Impl : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases swapIdentity_20 (ρ 1) (ρ 2) (ρ 3) h1 (kInProof ▸ hNeInProof 2 0 (by decide))
      (kInProof ▸ hNeInProof 3 0 (by decide)) (hNeInProof 1 2 (by decide)) (hNeInProof 1 3 (by decide))
      (hNeInProof 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, unfoldInvDivEq_3 D w u (swap 1 (ρ 1) 3)]
  rw [e3Impl]
  exact hi

theorem maxBound_116 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have hValueNonneg : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with he2Impl
  have key : jjImpl D δ (-x) (-y) = jjImpl D δ x y + ((e2 / y) * subringIdentity D x - (e1 / x) * subringIdentity D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [he2Impl]; ring
    simp only [jjImpl, symbol, subringIdentity, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (subringIdentity D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (subringIdentity D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem subLePow_11 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (h1Impl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h2' : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (prodMemF D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hSubMembership := hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl
  have aevalInProof_81 : maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := unfoldLeAntisymmEq_30 _ _ _
  have hzvImpl : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound (u ∘ σ) := fun h => hz (permSwapMap_2 D S.finsuppStrictBound u σ hσ h)
  have hCardLeR : Arithmetic.LevelSeven.dEqAdd D S.finsuppStrictBound S.δ0 u = (max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
      (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← hSubMembership.2.1 σ]
    simp only [Arithmetic.LevelSeven.dEqAdd, hzvImpl, ↓reduceDIte]
  set v := u ∘ σ with hvImpl
  set M := max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound v) (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.finsuppStrictBound with hw
  set N := maxCoordinateValuation w u with hN
  have hvne : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have hv0Impl : v 0 = u 0 := by simp [hvImpl, hσ]
  have hw0 : w (v 0) = N := h2'.trans aevalInProof_81
  have inlInr : N ≠ 0 := by rw [← hw0]; simpa using hvne 0
  have hNpos : 0 < N := zero_lt_iff.mpr inlInr
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    aevalInProof_81 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hprodImpl : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have modularGroup : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (hvne 1) (hvne 3)
  have hy0 : y ≠ 0 := div_ne_zero (hvne 2) (hvne 3)
  set s := max (w (jjImpl D S.δ0 x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hs
  have tj : P * w (jjImpl D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : matrixIdentityEqToP D w S.δ0 v = P * w (jjImpl D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [matrixIdentityEqToP, map_mul, map_pow, aevalInProof_81, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (subringIdentity D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have hSubringIdentityIdentity_16 : pp D w v a 3 = w (v a) * w (v 3) * w (subringIdentity D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, aevalInProof_81]
    rw [hSubringIdentityIdentity_16, modularGroup]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (subringIdentity D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (subringIdentity D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (subringIdentity D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ hNpos).2 (by simpa using hle b)
      _ = _ := mul_one _
  have matrixAddBoundGt : P * w (subringIdentity D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (subringIdentity D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have existsSubalgebraIsAlgebraic : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (jjImpl D S.δ0 x y) ∨ s = w (subringIdentity D x) ∨ s = w (subringIdentity D y) := by
      rcases max_choice (w (jjImpl D S.δ0 x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (subringIdentity D x)) (w (subringIdentity D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have heightLeFinrank : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have hSubringIdentityIdentity_52 : ∀ z : F, subringIdentity D (-z) = subringIdentity D z := fun z => by simp [subringIdentity, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [hSubringIdentityIdentity_52, hSubringIdentityIdentity_52]
    exact max_le (maxBound_116 D w S.δ0 (by simpa using S.subgroupEquivIdentity) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (hvne 1)) (hvne 3))
    (div_ne_zero (neg_ne_zero.mpr (hvne 2)) (hvne 3))
  have hXY : w (prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le heightLeFinrank 2))
  rw [hCardLeR]
  unfold isUnitIffEval
  rw [← sub_div, hv0Impl, hprodImpl]
  have e3Impl : w ((∏ i, v i) ^ 2 * ((prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← hv0Impl]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [e3Impl]
  have e4 : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (prodMemF D S.δ0 q0 v - prodMemF D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [e4, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le existsSubalgebraIsAlgebraic 14)

theorem subringIdentityIdentity_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_67 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  simp only [subringIdentity, Derivation.map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (subringIdentity D (b / a)) = w (subringIdentity D (a / b)) := by
  have e := subringIdentityIdentity_126 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  rw [e1] at e
  have : subringIdentity D (b / a) = - subringIdentity D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem subringIdentityIdentity_178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D (x / z) - subringIdentity D (y / z) := by
  have e := subringIdentityIdentity_126 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem addLeMax_32 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have hw2Impl : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ hw2Impl]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem valueEqZero_1299 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem addBound_466 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, valueEqZero_1299 w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem maxBound_82 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (jjImpl D δ (-A) (-B)) ≤ max (w (jjImpl D δ A B)) (max (w (subringIdentity D A)) (w (subringIdentity D B))) := by
  have key : jjImpl D δ (-A) (-B) = jjImpl D δ A B +
      ((-((δ (-A) + δ A) / A)) * subringIdentity D B + ((δ (-B) + δ B) / B) * subringIdentity D A) / 2 := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (addLeMax_32 w h2 _ _ _ _ ?_ (addBound_466 w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact addBound_466 w δ hap hA
  · rw [max_comm]

theorem subIdentity_334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : jjImpl D δ B A = - jjImpl D δ A B := by
  simp only [jjImpl, symbol]
  ring

theorem addLeMax_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (jjImpl D δ (A / B) B⁻¹ + jjImpl D δ A B) ≤ max (w (subringIdentity D B)) (w (subringIdentity D (A / B))) := by
  have key : jjImpl D δ (A / B) B⁻¹ + jjImpl D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * subringIdentity D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * subringIdentity D (A / B)) / 2 := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine addLeMax_32 w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem maxBound_118 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (jjImpl D δ (x / y) (z / y)) ≤
      max (w (jjImpl D δ (x / z) (y / z))) (max (w (subringIdentity D (y / z))) (w (subringIdentity D (x / y)))) := by
  have h := addLeMax_48 D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show jjImpl D δ (x / y) (z / y) = (jjImpl D δ (x / y) (z / y) + jjImpl D δ (x / z) (y / z)) -
    jjImpl D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem bDistinct_3 : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem sizeLeMax_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (hNeInProof : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (jjImpl D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3)))) := by
  have hn := maxBound_82 D w δ hap h2 (div_ne_zero (hNeInProof a) (hNeInProof c))
    (div_ne_zero (hNeInProof b) (hNeInProof c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (jjImpl D δ (t a / t c) (t b / t c)))
      (max (w (subringIdentity D (t a / t c))) (w (subringIdentity D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, subringIdentityIdentity_67, subringIdentityIdentity_67]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have hAddEqValuation_2 := subringIdentityIdentity_109 D w (hNeInProof 1) (hNeInProof 2)
  have hAddEqValuation_5 := subringIdentityIdentity_109 D w (hNeInProof 1) (hNeInProof 3)
  have hAddEqValuation_4 := subringIdentityIdentity_109 D w (hNeInProof 2) (hNeInProof 3)
  have s := fun i j => congrArg w (subIdentity_334 D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (subIdentity_334 D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (subIdentity_334 D δ (t i / t 1) (t j / t 1))
  have hMaxBoundIdentity_3 := maxBound_118 D w δ hap h2 (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
  have hMaxBoundIdentity_2 := maxBound_118 D w δ hap h2 (hNeInProof 2) (hNeInProof 1) (hNeInProof 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [hAddEqValuation_4]
    refine max_le (hMaxBoundIdentity_3.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, hAddEqValuation_4]
    refine max_le (hMaxBoundIdentity_3.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at hMaxBoundIdentity_2
    rw [hAddEqValuation_2] at hMaxBoundIdentity_2
    rw [hAddEqValuation_2, hAddEqValuation_5]
    refine max_le (hMaxBoundIdentity_2.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at hMaxBoundIdentity_2
    rw [hAddEqValuation_2] at hMaxBoundIdentity_2
    rw [s1 2 3, hAddEqValuation_2, hAddEqValuation_5]
    refine max_le (hMaxBoundIdentity_2.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem unfoldLeAntisymmEq_10 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : maxCoordinateValuation w (t ∘ π) = maxCoordinateValuation w t := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem unfoldEqInProof_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [unfoldLeAntisymmEq_10]
  rfl

theorem arithmeticIdentity_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (t ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w t := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  simp only [unfoldEqInProof_26]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem unfoldValuationEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, subringIdentityIdentity_109 D w hj hi, mul_comm (w (t i))]

theorem nonnegativeUnfoldMap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (hNeInProof : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : CondSuccCondition D w t → CondSuccCondition D w (t ∘ π) := by
  rintro ⟨hn, hb1, coeffInProof_53⟩
  have hnn : pairedWronskianRatio D w (t ∘ π) = pairedWronskianRatio D w t := by
    unfold pairedWronskianRatio
    rw [unfoldEqInProof_26, unfoldEqInProof_26, h0, h1]
    rcases h23 with ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩
    · rw [e2, e3Impl]
    · rw [e2, e3Impl, unfoldValuationEq_2 D w t (hNeInProof 3) (hNeInProof 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, arithmeticIdentity_27]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, e3Impl⟩ | ⟨_, e3Impl⟩
    · rw [e3Impl]; exact coeffInProof_53
    · rw [e3Impl]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w coeffInProof_53]
      exact coeffInProof_53

theorem addNeZero_39 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (hNeInProof : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = maxCoordinateValuation w t) (valuationAlgebraMap_5 : ¬ CondSuccCondition D w t) (hznImpl : pairedWronskianRatio D w t < Arithmetic.LevelSeven.maxWronskianRatio D w t) :
    smallerPairValuationRatio w t ≤ w (t 0 + t 1) / maxCoordinateValuation w t ∧ smallerPairValuationRatio w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (hNeInProof i)
  have hn : 0 < maxCoordinateValuation w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ maxCoordinateValuation w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold smallerPairValuationRatio
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact valuationAlgebraMap_5 ⟨hznImpl, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem prodLeArithmetic {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (hNeInProof : ∀ i, t i ≠ 0) (h0 : w (t 0) = maxCoordinateValuation w t) (valuationAlgebraMap_5 : ¬ CondSuccCondition D w t)
    (hznImpl : pairedWronskianRatio D w t < Arithmetic.LevelSeven.maxWronskianRatio D w t)
    (hX : w X ≤ w 2 * max (w (jjImpl D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
  have hT : t 0 ≠ 0 := hNeInProof 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨hscImpl, hScNeZero⟩ := addNeZero_39 D w t hs hNeInProof h0 valuationAlgebraMap_5 hznImpl
  have hPowEqPowPos_40 : 0 < smallerPairValuationRatio w t ^ 5 := pow_pos (zero_lt_iff.2 hScNeZero) 5
  have SubmoduleMatrixCondition_2 : (Arithmetic.LevelSeven.maxWronskianRatio D w t * pairedWronskianRatio D w t) ^ 7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_left (le_max_left _ _)
  have DerivationMvPowerSeriesCondition : ((w (t 0 + t 1) / maxCoordinateValuation w t) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w t ^ 2 / smallerPairValuationRatio w t ^ 5) ^ 7 ≤
      Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
  have hasSumTerm : Arithmetic.LevelSeven.maxNonnegative D w δ t ^ 14 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_max_of_le_right (le_max_right _ _)
  have A2 : Arithmetic.LevelSeven.maxWronskianRatio D w t ^ 2 * smallerPairValuationRatio w t ^ 2 ≤
      (w (t 0 + t 1) / maxCoordinateValuation w t) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w t ^ 2 / smallerPairValuationRatio w t ^ 5 := by
    rw [le_div_iff₀ hPowEqPowPos_40]
    calc Arithmetic.LevelSeven.maxWronskianRatio D w t ^ 2 * smallerPairValuationRatio w t ^ 2 * smallerPairValuationRatio w t ^ 5
        = Arithmetic.LevelSeven.maxWronskianRatio D w t ^ 2 * smallerPairValuationRatio w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ Arithmetic.LevelSeven.maxWronskianRatio D w t ^ 2 * (w (t 0 + t 1) / maxCoordinateValuation w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hscImpl 7)
      _ = _ := mul_comm _ _
  have hSubringIdentityIdentity_38 : ∀ i j, pp D w t i j = w (t i * t j * subringIdentity D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * subringIdentity D (t i / t j) ^ 7 / t 0 ^ 2) ≤ Arithmetic.LevelSeven.maxWronskianRatio D w t := by
    intro i j
    rw [← hSubringIdentityIdentity_38]
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have hByIdentity_812 : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ smallerPairValuationRatio w t := by
    intro i hi
    unfold smallerPairValuationRatio
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (subringIdentity D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * subringIdentity D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (subringIdentity D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        Arithmetic.LevelSeven.maxNonnegative_2 D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ DerivationMvPowerSeriesCondition
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (hByIdentity_812 k hk) 2)).trans A2
  rcases max_choice (w (jjImpl D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) hasSumTerm)
    unfold Arithmetic.LevelSeven.maxNonnegative at ⊢
    simp only [valuationAlgebraMap_5, h0, ↓reduceIte]
    unfold matrixIdentityEqToP
    rw [← h0, show (∏ i, t i) ^ 2 * (jjImpl D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * jjImpl D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3)))) (w (subringIdentity D (t 2 / t 3)))
    with hm2Impl | hm2Impl <;> rw [hm2Impl] at hX
  · rcases max_choice (w (subringIdentity D (t 1 / t 2))) (w (subringIdentity D (t 1 / t 3))) with hMBound | hMBound <;>
      rw [hMBound] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ SubmoduleMatrixCondition_2)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (subringIdentity D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * subringIdentity D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * subringIdentity D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ pairedWronskianRatio D w t := by
      rw [← hSubringIdentityIdentity_38]
      unfold pairedWronskianRatio
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * subringIdentity D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * subringIdentity D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * subringIdentity D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem subLePow_7 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (h1Impl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h2' : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (prodMemF D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.subgroupEquivIdentity
  unfold Arithmetic.LevelSeven.dEqAdd
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = toFunInvFun hz.choose u := ⟨_, rfl⟩
  have hspec : pairedWronskianRatio D S.finsuppStrictBound t < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have inlInProof_57 : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have ht0Impl : t 0 = u 0 := by rw [htu, Function.comp_apply, inlInProof_57]
  have hprodImpl : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.finsuppStrictBound (t 0) = maxCoordinateValuation S.finsuppStrictBound t := by
    rw [htu, unfoldLeAntisymmEq_10, Function.comp_apply, inlInProof_57]
    simpa [hσ, unfoldLeAntisymmEq_10] using h2'
  have hznImpl : pairedWronskianRatio D S.finsuppStrictBound t < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound t := by
    rw [htu, arithmeticIdentity_27]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have hvImpl : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have kInProof : ρ 0 = 0 := by simp [hρ, hσ, inlInProof_57]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := bDistinct_3 (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (kInProof.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (kInProof.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (kInProof.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have valuationAlgebraMap_5 : ¬ CondSuccCondition D S.finsuppStrictBound t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 epsInProof_12
      apply h1Impl j
      have e : toFunInvFun j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [hvImpl]; rfl
      rw [e]
      refine nonnegativeUnfoldMap D S.finsuppStrictBound t hsum htne _ ?_ e1 epsInProof_12 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, kInProof]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := sizeLeMax_4 D S.finsuppStrictBound S.δ0 hap ofMulPow_2 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d _ _ hg hh'
  have hX : S.finsuppStrictBound (prodMemF D S.δ0 q0 (u ∘ σ) - prodMemF D (S.δ d) (q d) (u ∘ σ)) ≤ S.finsuppStrictBound 2 *
      max (S.finsuppStrictBound (jjImpl D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.finsuppStrictBound (subringIdentity D (t 1 / t 2)))
        (S.finsuppStrictBound (subringIdentity D (t 1 / t 3)))) (S.finsuppStrictBound (subringIdentity D (t 2 / t 3)))) ^ 2 := by
    unfold prodMemF
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [hvImpl]
    gcongr
    exact hsize
  have hs := prodLeArithmetic D S.finsuppStrictBound S.δ0 t _ hsum htne h0t valuationAlgebraMap_5 hznImpl hX
  rw [hprodImpl, ht0Impl] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold isUnitIffEval
  rw [e, ← sub_div]
  exact hs

theorem unfoldLeAntisymmEq_50 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordinateValuation w (a ∘ τ) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem subringIdentityIdentity_166 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold subringIdentity
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem unfoldOddEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [subringIdentityIdentity_166 D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem compApplyEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, unfoldLeAntisymmEq_50]

theorem arithmeticIdentity_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (a ∘ τ) = Arithmetic.LevelSeven.maxWronskianRatio D w a := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [compApplyEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [compApplyEq] using this

theorem bNeSwap :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem notFinCasesInjective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) : ¬ NonnegativeMaxNonnegativeCondition D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have hPowEqPowSucc : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have hNeInProof : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l existsDenCast h => existsDenCast (σ.injective h)
  rw [arithmeticIdentity_41] at hi
  have key := bNeSwap (σ 1) (σ 2) (σ 3) (hNeInProof 1 (by decide)) (hNeInProof 2 (by decide))
    (hNeInProof 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← hPowEqPowSucc] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [Arithmetic.LevelSeven.pairedWronskianRatio, toFunInvFun]
    rw [compApplyEq D w (u ∘ σ), compApplyEq D w (u ∘ σ),
      compApplyEq D w u σ, compApplyEq D w u σ, compApplyEq D w u,
      compApplyEq D w u]
    rw [e0, e1]
    rcases he with ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩
    · rw [e2, e3Impl]
    · rw [e2, e3Impl]
      congr 1
      exact unfoldOddEq D w u hu0 _ _

theorem sizeLeMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) := by
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := fun x => by simp [subringIdentity, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [jjImpl, h2]
  have key : jjImpl D δ (-a) (-b) = jjImpl D δ a b +
      ((δ (-b) + δ b) / b * subringIdentity D a - (δ (-a) + δ a) / a * subringIdentity D b) / 2 := by
    simp only [jjImpl, symbol, subringIdentity, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (subringIdentity D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (subringIdentity D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem equivLePow_2 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (h1Impl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h0Impl : S.finsuppStrictBound ((u ∘ σ) 0) < maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h3Impl : S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u (((u ∘ σ) 0 * prodMemF D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hNeInProof : ∀ i, u i ≠ 0 := hu.ne
  have hv0Impl : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hIrredDistinct : S.finsuppStrictBound ((u ∘ σ) 0) = S.finsuppStrictBound (u 0) := by rw [hv0Impl]
  have hN : maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := unfoldLeAntisymmEq_50 _ _ _
  rw [hN] at h0Impl h2' h3Impl
  have hA0Impl : S.finsuppStrictBound (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNeInProof 0)
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← h3Impl]; exact (Valuation.ne_zero_iff _).2 (hNeInProof _)
  have hAN : S.finsuppStrictBound (u 0) ≤ maxCoordinateValuation S.finsuppStrictBound u := by rw [← hIrredDistinct]; exact h0Impl.le
  have hV1 : S.finsuppStrictBound ((u ∘ σ) 1) ≤ maxCoordinateValuation S.finsuppStrictBound u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hNeInProof _) (hNeInProof _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hNeInProof _) (hNeInProof _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have c3Impl : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have permInProof_12 : ∀ δ qq : F → F, prodMemF D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [prodMemF]
    rw [c1, c2, c3Impl, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have heightLeFinrank := sizeLeMax_6 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity _ _ hx1 hx0
  rw [permInProof_12, permInProof_12]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u = dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl).2.1 σ).symm
  have hzvImpl := notFinCasesInjective D S.finsuppStrictBound u hNeInProof σ hσ hz
  rw [hCardLeR]
  unfold Arithmetic.LevelSeven.dEqAdd
  simp only [hzvImpl, ↓reduceDIte]
  have hprodImpl : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.finsuppStrictBound (∏ i, u i) = S.finsuppStrictBound (u 0) * S.finsuppStrictBound ((u ∘ σ) 1) * maxCoordinateValuation S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u := by
    rw [hprodImpl, map_prod]
    simp only [Fin.prod_univ_four]
    rw [hIrredDistinct, h2', h3Impl]
  have hjk : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.finsuppStrictBound (∏ i, u i) *
      S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      maxCoordinateValuation S.finsuppStrictBound u ^ 4 := by
    unfold matrixIdentityEqToP
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, unfoldLeAntisymmEq_50, hN, map_mul, map_pow, c1, c2, c3Impl]
  have hMulIdentity_271 : pp D S.finsuppStrictBound (u ∘ σ) 1 3 = S.finsuppStrictBound ((u ∘ σ) 1) * maxCoordinateValuation S.finsuppStrictBound u *
      S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / maxCoordinateValuation S.finsuppStrictBound u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h3Impl, hN]
  have hDir : pp D S.finsuppStrictBound (u ∘ σ) 0 3 = S.finsuppStrictBound (u 0) * maxCoordinateValuation S.finsuppStrictBound u *
      S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / maxCoordinateValuation S.finsuppStrictBound u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, h3Impl, hN, hIrredDistinct]
  unfold isUnitIffEval
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [hIrredDistinct, h2']
  set M := max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
    (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.finsuppStrictBound (u 0) with hA'
  set N := maxCoordinateValuation S.finsuppStrictBound u with hN'
  set P := S.finsuppStrictBound (∏ i, u i) with hP'
  set s := size D S.finsuppStrictBound S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set Vleft := S.finsuppStrictBound ((u ∘ σ) 1) with hV1'
  have hNpos : (0 : Γ) < N := zero_lt_iff.2 inlInr
  have hDivLeOneIdentity_2 : A / N ≤ 1 := (div_le_one₀ hNpos).2 hAN
  have hVleftEqDivLeOne : Vleft / N ≤ 1 := (div_le_one₀ hNpos).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 heightLeFinrank with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le hDivLeOneIdentity_2)
        _ = matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (Vleft * N * S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ Vleft * N * S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le hDivLeOneIdentity_2)
        _ = pp D S.finsuppStrictBound (u ∘ σ) 1 3 := hMulIdentity_271.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (Vleft / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le hDivLeOneIdentity_2) hVleftEqDivLeOne)
        _ = pp D S.finsuppStrictBound (u ∘ σ) 0 3 := hDir.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - natDegreeIdentity D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.finsuppStrictBound 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.finsuppStrictBound 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.finsuppStrictBound 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.finsuppStrictBound 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem unfoldLeAntisymmEq_3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : maxCoordinateValuation w (a ∘ π) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem arithmeticIdentity_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    Arithmetic.LevelSeven.pp D w (a ∘ π) i j = Arithmetic.LevelSeven.pp D w a (π i) (π j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [unfoldLeAntisymmEq_3]
  rfl

theorem arithmeticIdentity_33 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (a ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w a := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [arithmeticIdentity_54]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : Arithmetic.LevelSeven.pp D w a c.1 c.2 =
        Arithmetic.LevelSeven.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [arithmeticIdentity_54, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem subringIdentityIdentity_210 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_156 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem arithmeticIdentity_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    Arithmetic.LevelSeven.pp D w a i j = Arithmetic.LevelSeven.pp D w a j i := by
  unfold Arithmetic.LevelSeven.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, subringIdentityIdentity_210 D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem arithmeticLevelSeven_19 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : Arithmetic.LevelSeven.SubMatrixRelEqCases D a) (π : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem maxStrictBound_4 (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have derivationMatrixGt : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have hWittVectorEqBy : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have hWittVectorEqBy_2 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem addZeroMapZeroLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem addLeMul_35 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (addZeroMapZeroLe hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem addBound_709 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (addZeroMapZeroLe hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem mulBoundInProof_446 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem unfoldSymbolEq_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  ring

theorem subLeMax_40 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (jjImpl D δ (-a) (-b) - jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact addLeMul_35 hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact addLeMul_35 hδ b
  have key : jjImpl D δ (-a) (-b) - jjImpl D δ a b =
      ((δ (-b) + δ b) / b * subringIdentity D a - (δ (-a) + δ a) / a * subringIdentity D b) / 2 := by
    unfold jjImpl symbol subringIdentity
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem addLeMax_45 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (jjImpl D δ a⁻¹ (b / a) + jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := addBound_709 hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact mulBoundInProof_446 hδ a b ha
  have key : jjImpl D δ a⁻¹ (b / a) + jjImpl D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (subringIdentity D b - subringIdentity D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * subringIdentity D a) / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 hw2Impl)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem divEqMulInvMulLeMulLeftLe_2 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem powEqMul_122 {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem powEqMul_77 {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem powIdentity_903 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : maxCoordinateValuation w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    matrixIdentityEqToP D w δ b = w (a0 / a2) * w (a1 / a2) * w (jjImpl D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold matrixIdentityEqToP
  rw [hb, hn, powEqMul_77 w _ _ _ _ _ h2 h32, map_pow]

theorem equivIdentity_28 {F : Type} (b : Fin 4 → F) :
    existsFrameFlat b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem arithmeticBound_38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / maxCoordinateValuation w a) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w a ^ 2 / smallerPairValuationRatio w a ^ 5) ^ 7 ≤
      Arithmetic.LevelSeven.maxNonnegative_2 D w δ a ∧ Arithmetic.LevelSeven.maxNonnegative D w δ a ^ 14 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ a := by
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem maxLeR_4 (tendstoGtAtTop r1 μ β E A B MatrixSuccCondition J R : Γ) (hμ : μ ≠ 0)
    (h0 : tendstoGtAtTop ≤ 1) (h1 : r1 ≤ 1) (hLe_118 : tendstoGtAtTop ≤ μ) (hR1Bound : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : tendstoGtAtTop * B ^ 7 ≤ E) (hJImpl : J ≤ max MatrixSuccCondition (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (hR2Impl : (tendstoGtAtTop * r1 * MatrixSuccCondition ^ 7) ^ 14 ≤ R) :
    (tendstoGtAtTop ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have h8Impl : tendstoGtAtTop ^ 8 ≤ tendstoGtAtTop ^ 2 := by
    rw [show tendstoGtAtTop ^ 8 = tendstoGtAtTop ^ 2 * tendstoGtAtTop ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have hZImpl : max J (max A B) ≤ max MatrixSuccCondition (max A B) := max_le hJImpl (le_max_right _ _)
  have hmuImpl : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : tendstoGtAtTop ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((tendstoGtAtTop * r1 * MatrixSuccCondition ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' hZImpl 14) _).trans ?_
    rcases max_choice MatrixSuccCondition (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left h8Impl _) _
    · refine le_max_of_le_left (le_trans ?_ hmuImpl)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc tendstoGtAtTop ^ 8 * r1 ^ 2 * A ^ 14 = tendstoGtAtTop ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (h8Impl.trans (pow_le_pow_left' hLe_118 2)) (pow_le_pow_left' hA 2)
      · calc tendstoGtAtTop ^ 8 * r1 ^ 2 * B ^ 14 = (tendstoGtAtTop ^ 6 * r1 ^ 2) * (tendstoGtAtTop * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show tendstoGtAtTop ^ 8 = tendstoGtAtTop ^ 6 * tendstoGtAtTop ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' hR1Bound 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((tendstoGtAtTop * r1 * MatrixSuccCondition ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((tendstoGtAtTop * r1 * MatrixSuccCondition ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (tendstoGtAtTop * r1 * MatrixSuccCondition ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := hR2Impl

theorem maxLeR_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R MatrixSuccCondition J : Γ)
    (hvImpl : ∀ i, v i ≠ 0) (swapApplyDef : w (v 0) ≤ w (v 2)) (hH1NeZero : w (v 1) ≤ w (v 2))
    (valuationIdentity_252 : w (v 3) = w (v 2)) (hna : maxCoordinateValuation w a = w (v 2))
    (hep : Arithmetic.LevelSeven.maxWronskianRatio D w a = Arithmetic.LevelSeven.maxWronskianRatio D w v) (hValuationLeOne : maxCoordinateValuation w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : Arithmetic.LevelSeven.maxNonnegative D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * MatrixSuccCondition ^ 7)
    (hJImpl : J ≤ max MatrixSuccCondition (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 3)))))
    (hR : R = Arithmetic.LevelSeven.maxNonnegative_2 D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl 2)
  have mulRightInProof : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (hvImpl 0) (le_antisymm hm0 zero_le)
  have hscImpl : smallerPairValuationRatio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [smallerPairValuationRatio, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have hArithmeticEqSubringIdentity : Arithmetic.LevelSeven.pp D w v 1 3 = w (v 1 / v 2) * w (subringIdentity D (v 1 / v 3)) ^ 7 := by
    unfold Arithmetic.LevelSeven.pp; rw [hValuationLeOne, powEqMul_122 w _ _ _ _ (hvImpl 2) valuationIdentity_252, map_pow]
  have hArithmeticEqSubringIdentity_2 : Arithmetic.LevelSeven.pp D w v 0 3 = w (v 0 / v 2) * w (subringIdentity D (v 0 / v 3)) ^ 7 := by
    unfold Arithmetic.LevelSeven.pp; rw [hValuationLeOne, powEqMul_122 w _ _ _ _ (hvImpl 2) valuationIdentity_252, map_pow]
  have hE : ∀ i j, Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.maxWronskianRatio D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := arithmeticBound_38 D w δ a
  refine maxLeR_4 _ _ (smallerPairValuationRatio w a) (w (a 0 + a 1) / maxCoordinateValuation w a) (Arithmetic.LevelSeven.maxWronskianRatio D w a) _ _ MatrixSuccCondition J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hJImpl ?_ ?_
  · rw [hscImpl]; exact div_ne_zero mulRightInProof hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact swapApplyDef
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact hH1NeZero
  · rw [hr0, hscImpl]; exact divEqMulInvMulLeMulLeftLe_2 hm0
  · rw [hr1, hscImpl]; exact divEqMulInvMulLeMulLeftLe_2 hm1
  · rw [hscImpl, hna]; exact divEqMulInvMulLeMulLeftLe_2 hbe
  · rw [← hArithmeticEqSubringIdentity]; exact hE 1 3
  · rw [← hArithmeticEqSubringIdentity_2]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem equivLePow_4 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (h1Impl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h0Impl : S.finsuppStrictBound ((u ∘ σ) 0) < maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h3Impl : S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u (((u ∘ σ) 0 * prodMemF D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hvImpl : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := arithmeticLevelSeven_19 hu σ
  have hSwapApplyDef_9 := (hS K F D u hu S.finsuppStrictBound S.δ0 q0 hsmImpl S.subgroupEquivIdentity hq0Impl).2.1
  have hArithmeticEqLam : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) = dEqAdd D S.finsuppStrictBound S.δ0 u := hSwapApplyDef_9 σ
  have hCardLeR : ∀ τ : Perm (Fin 4), dEqAdd D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ τ) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    fun τ => hSwapApplyDef_9 (τ.trans σ)
  have hArithmeticIdentity_41 : Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) :=
    (arithmeticIdentity_33 D S.finsuppStrictBound u σ).symm
  have hprodImpl : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have dirInProof_13 : toFunInvFun i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [toFunInvFun]
  rw [dirInProof_13, hArithmeticIdentity_41] at hi
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at hi
  simp only [arithmeticIdentity_54 D S.finsuppStrictBound (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have kInProof : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := maxStrictBound_4 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound (u ∘ σ))
    (arithmeticIdentity_38 D S.finsuppStrictBound (u ∘ σ) hvImpl.ne) _ kInProof _ hi
  clear hi dirInProof_13 kInProof
  generalize u ∘ σ = v at *
  have hNeInProof := hvImpl.ne
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have hValuationLeOne : maxCoordinateValuation S.finsuppStrictBound v = S.finsuppStrictBound (v 2) := h2'.symm
  have valuationIdentity_252 : S.finsuppStrictBound (v 3) = S.finsuppStrictBound (v 2) := h3Impl.trans h2'.symm
  have hnz : S.finsuppStrictBound (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNeInProof 2)
  have hle : ∀ k, S.finsuppStrictBound (v k) ≤ S.finsuppStrictBound (v 2) := fun k => by
    rw [← hValuationLeOne]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ k)
  have hx0 : S.finsuppStrictBound (v 0) < S.finsuppStrictBound (v 2) := by rw [← hValuationLeOne]; exact h0Impl
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have s3Impl : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, prodMemF D δ qq (v ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [prodMemF, Function.comp_apply, s1, s2, s3Impl, neg_div]
  have hDivNeZeroDistinct_8 : v 1 / v 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hDivNeZeroDistinct_12 : v 0 / v 3 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 3)
  have hDifferentiableAtIdentity := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 hDivNeZeroDistinct_8) (neg_ne_zero.2 hDivNeZeroDistinct_12)
  rw [hhf, hhf]
  generalize natDegreeIdentity D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at hDifferentiableAtIdentity ⊢
  generalize natDegreeIdentity D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = HdImpl at hDifferentiableAtIdentity ⊢
  generalize subringIdentity D (v 1 / v 3) * gam D v / v 2 = c
  have heightLeFinrank : size D S.finsuppStrictBound S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
    simp only [size, subringIdentityIdentity_156]
  have hY : S.finsuppStrictBound (H0 - HdImpl) ≤ S.finsuppStrictBound 2 * (max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← heightLeFinrank]; exact hDifferentiableAtIdentity
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← hZImpl] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * HdImpl / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - HdImpl) ^ 7 := by
    have := hNeInProof 0; have := hNeInProof 1; have := hNeInProof 2; have := hNeInProof 3
    rw [hprodImpl, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * HdImpl / v 2 ^ 2 + c) =
      v 0 * (H0 - HdImpl) / v 2 ^ 2 by ring]
    field_simp
  have hMapDivIdentity_9 : S.finsuppStrictBound (v 3 / v 2) = 1 := by rw [map_div₀, valuationIdentity_252, div_self hnz]
  have hnuImpl : isUnitIffEval S.finsuppStrictBound u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * HdImpl / v 2 ^ 2 + c)) ≤
      S.finsuppStrictBound 2 ^ 49 * (S.finsuppStrictBound (v 0 / v 2) ^ 8 * S.finsuppStrictBound (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold isUnitIffEval
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hMapDivIdentity_9, one_pow,
      mul_one]
    calc _ ≤ (S.finsuppStrictBound (v 0 / v 2) ^ 8 * S.finsuppStrictBound (v 1 / v 2) ^ 2 * (S.finsuppStrictBound 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine hnuImpl.trans (mul_le_mul_right ?_ _)
  rw [hZImpl]
  have hCoeffEqMulZero : S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
    have e := subLeMax_40 D S.subgroupEquivIdentity (v 1 / v 3) (v 0 / v 3) hDivNeZeroDistinct_8 hDivNeZeroDistinct_12 ofMulPow_2
    rw [show jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have argumentInProof_6 : ¬ Arithmetic.LevelSeven.CondSuccCondition D S.finsuppStrictBound v := by
      have h := h1Impl 0
      rwa [show toFunInvFun 0 v = v by funext x; simp [toFunInvFun]] at h
    have hnn : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound v < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound v := hc
    have hR := (hS K F D v hvImpl S.finsuppStrictBound S.δ0 q0 hsmImpl S.subgroupEquivIdentity hq0Impl).2.2 hnn
    have hjs : Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound (v 0 / v 2) * S.finsuppStrictBound (v 1 / v 2) *
        S.finsuppStrictBound (jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [Arithmetic.LevelSeven.maxNonnegative, if_neg argumentInProof_6, if_neg (ne_of_lt h0Impl),
        powIdentity_903 D S.finsuppStrictBound S.δ0 (existsFrameFlat v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (hNeInProof 2) valuationIdentity_252]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [equivIdentity_28, unfoldLeAntisymmEq_3, hValuationLeOne]
    have hJImpl : S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.finsuppStrictBound (jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
      have e := addLeMax_45 D S.subgroupEquivIdentity (v 1 / v 3) (v 0 / v 3) hDivNeZeroDistinct_8 hDivNeZeroDistinct_12 ofMulPow_2
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (hNeInProof 3)]
      rw [e1, e2] at e
      refine hCoeffEqMulZero.trans (max_le ?_ (le_max_right _ _))
      rw [show jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1) + jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 1))) (max (S.finsuppStrictBound (v 2)) (S.finsuppStrictBound (v 3))) ≤
        S.finsuppStrictBound (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.finsuppStrictBound (v 0 + v 1) < S.finsuppStrictBound (v 1) ∧ S.finsuppStrictBound (v 0 + v 1) < S.finsuppStrictBound (v 3)) :=
        fun h => argumentInProof_6 (by unfold Arithmetic.LevelSeven.CondSuccCondition; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.finsuppStrictBound e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, valuationIdentity_252] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← hArithmeticEqLam, hR]
    exact maxLeR_3 D S.finsuppStrictBound S.δ0 v v _ _ _ hNeInProof hx0.le (hle 1) valuationIdentity_252 hValuationLeOne rfl hValuationLeOne
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs hJImpl rfl
  ·
    obtain ⟨τ, t0, t1, t2, t3Impl⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [t3Impl]
    have hnn : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (v ∘ τ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (v ∘ τ) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [arithmeticIdentity_54, arithmeticIdentity_54, arithmeticIdentity_33, t0, t1, t2, t3Impl]; exact hc
    have hR := (hS K F D (v ∘ τ) (arithmeticLevelSeven_19 hvImpl τ) S.finsuppStrictBound S.δ0 q0 hsmImpl S.subgroupEquivIdentity hq0Impl).2.2 hnn
    have hsum : S.finsuppStrictBound ((v ∘ τ) 0 + (v ∘ τ) 1) = S.finsuppStrictBound (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hx0
    have argumentInProof_6 : ¬ Arithmetic.LevelSeven.CondSuccCondition D S.finsuppStrictBound (v ∘ τ) := by
      intro hN
      unfold Arithmetic.LevelSeven.CondSuccCondition at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : maxCoordinateValuation S.finsuppStrictBound (v ∘ τ) = S.finsuppStrictBound (v 2) := by rw [unfoldLeAntisymmEq_3, hValuationLeOne]
    have hjs : Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 (v ∘ τ) = S.finsuppStrictBound (v 0 / v 2) * S.finsuppStrictBound (v 1 / v 2) *
        S.finsuppStrictBound (jjImpl D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [Arithmetic.LevelSeven.maxNonnegative, if_neg argumentInProof_6, if_pos (by rw [a0, hna]),
        powIdentity_903 D S.finsuppStrictBound S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (hNeInProof 2) valuationIdentity_252, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have hJImpl : S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.finsuppStrictBound (jjImpl D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
      rwa [unfoldSymbolEq_13 D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← hCardLeR τ, hR]
    refine maxLeR_3 D S.finsuppStrictBound S.δ0 v (v ∘ τ) _ _ _ hNeInProof hx0.le (hle 1) valuationIdentity_252 hna
      (arithmeticIdentity_33 D S.finsuppStrictBound v τ) hValuationLeOne ?_ ?_ ?_ hjs hJImpl rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (valuationIdentity_252 ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, t3Impl⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [t3Impl]
    have hnn : Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (v ∘ τ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (v ∘ τ) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [arithmeticIdentity_54, arithmeticIdentity_54, arithmeticIdentity_33, t0, t1, t2, t3Impl]; exact hc
    have hR := (hS K F D (v ∘ τ) (arithmeticLevelSeven_19 hvImpl τ) S.finsuppStrictBound S.δ0 q0 hsmImpl S.subgroupEquivIdentity hq0Impl).2.2 hnn
    have hsum : S.finsuppStrictBound ((v ∘ τ) 0 + (v ∘ τ) 1) = S.finsuppStrictBound (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.finsuppStrictBound
        (show S.finsuppStrictBound (v 0) < S.finsuppStrictBound (v 3) by rw [valuationIdentity_252]; exact hx0), valuationIdentity_252]
    have argumentInProof_6 : ¬ Arithmetic.LevelSeven.CondSuccCondition D S.finsuppStrictBound (v ∘ τ) := by
      intro hN
      unfold Arithmetic.LevelSeven.CondSuccCondition at hN
      have h := hN.2.1
      rw [hsum, a1, valuationIdentity_252] at h
      exact lt_irrefl _ h
    have hna : maxCoordinateValuation S.finsuppStrictBound (v ∘ τ) = S.finsuppStrictBound (v 2) := by rw [unfoldLeAntisymmEq_3, hValuationLeOne]
    have hjs : Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 (v ∘ τ) = S.finsuppStrictBound (v 0 / v 2) * S.finsuppStrictBound (v 1 / v 2) *
        S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [Arithmetic.LevelSeven.maxNonnegative, if_neg argumentInProof_6, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        powIdentity_903 D S.finsuppStrictBound S.δ0 (existsFrameFlat (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (hNeInProof 2) valuationIdentity_252]
      · show _ * _ * S.finsuppStrictBound (jjImpl D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [equivIdentity_28, unfoldLeAntisymmEq_3, hna]
    rw [← hCardLeR τ, hR]
    refine maxLeR_3 D S.finsuppStrictBound S.δ0 v (v ∘ τ) _ _ _ hNeInProof hx0.le (hle 1) valuationIdentity_252 hna
      (arithmeticIdentity_33 D S.finsuppStrictBound v τ) hValuationLeOne ?_ ?_ ?_ hjs (hCoeffEqMulZero) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (valuationIdentity_252 ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, valuationIdentity_252]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem unfoldLeAntisymmEq_52 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem swapApplyDefEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, unfoldLeAntisymmEq_52, Function.comp]

theorem arithmeticIdentity_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ τ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [swapApplyDefEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [swapApplyDefEq] using this

theorem subringIdentityIdentity_207 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D x⁻¹ = -subringIdentity D x := by
  by_cases hx : x = 0
  · simp [subringIdentity, hx]
  · simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem unfoldInvDivEq_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], subringIdentityIdentity_207,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem swapIdentity_14 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem permSwapMap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    NonnegativeMaxNonnegativeCondition D w (u ∘ τ) → NonnegativeMaxNonnegativeCondition D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with hMaxSqrtEqMax
  have hρ : toFunInvFun i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [toFunInvFun, ρ]
  have kInProof : ρ 0 = 0 := by
    simp only [hMaxSqrtEqMax, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have hNeInProof : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := kInProof ▸ hNeInProof 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, arithmeticIdentity_43] at hi
  have e1 : Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, swapApplyDefEq, kInProof]
  have e2 : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : toFunInvFun j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, swapApplyDefEq, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have e3Impl : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases swapIdentity_14 (ρ 1) (ρ 2) (ρ 3) h1 (kInProof ▸ hNeInProof 2 0 (by decide))
      (kInProof ▸ hNeInProof 3 0 (by decide)) (hNeInProof 1 2 (by decide)) (hNeInProof 1 3 (by decide))
      (hNeInProof 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, unfoldInvDivEq_7 D w u (swap 1 (ρ 1) 3)]
  rw [e3Impl]
  exact hi

theorem maxBound_163 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have hValueNonneg : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with he2Impl
  have key : jjImpl D δ (-x) (-y) = jjImpl D δ x y + ((e2 / y) * subringIdentity D x - (e1 / x) * subringIdentity D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [he2Impl]; ring
    simp only [jjImpl, symbol, subringIdentity, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (subringIdentity D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (subringIdentity D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem arithmeticLevelSeven_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π : Perm (Fin 4)) : Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem unfoldSymbolEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring

theorem unfoldSymbolEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  ring

theorem subringIdentityIdentity_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  simp only [subringIdentity, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem sizeBound_43 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (subringIdentity D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (subringIdentity D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (jjImpl D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (subringIdentity D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * subringIdentity D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have univPiFinset : w (subringIdentity D g * subringIdentity D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold natDegreeIdentity
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) univPiFinset)


theorem equivLePow (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (h1Impl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h0Impl : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h3Impl : S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hSubMembership := hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl
  have aevalInProof_81 : maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := unfoldLeAntisymmEq_52 _ _ _
  have hzvImpl : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound (u ∘ σ) := fun h => hz (permSwapMap D S.finsuppStrictBound u σ hσ h)
  have hCardLeR : Arithmetic.LevelSeven.dEqAdd D S.finsuppStrictBound S.δ0 u = (max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
      (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← hSubMembership.2.1 σ]
    simp only [Arithmetic.LevelSeven.dEqAdd, hzvImpl, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have hAddEqBy_5 : maxCoordinateValuation S.finsuppStrictBound (u ∘ τ) = maxCoordinateValuation S.finsuppStrictBound u := unfoldLeAntisymmEq_52 _ _ _
  set v := u ∘ σ with hvImpl
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, hvImpl, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, hvImpl, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, hvImpl, swap_apply_def]
  have c3Impl : (u ∘ τ) 3 = v 3 := by simp [hτ, hvImpl, swap_apply_def]
  set w := S.finsuppStrictBound with hw
  set N := maxCoordinateValuation w u with hN
  have hvne : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have hv0Impl : v 0 = u 0 := by simp [hvImpl, hσ]
  have hw0 : w (v 0) = N := h0Impl.trans aevalInProof_81
  have hw2Impl : w (v 2) = N := h2'.trans aevalInProof_81
  have hPowIdentity_11 : w (v 3) = N := h3Impl.trans aevalInProof_81
  have inlInr : N ≠ 0 := by rw [← hw0]; simpa using hvne 0
  have hNpos : 0 < N := zero_lt_iff.mpr inlInr
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    aevalInProof_81 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hprodImpl : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have ePImpl : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, hw2Impl, hPowIdentity_11]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (hvne 1) (hvne 3)
  have hb0Impl : v 0 / v 3 ≠ 0 := div_ne_zero (hvne 0) (hvne 3)
  set s := max (max (w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (subringIdentity D (v 1 / v 3))) (max (w (subringIdentity D (v 0 / v 3))) (w (subringIdentity D (v 2 / v 3))))) with hs
  set M := max (Arithmetic.LevelSeven.maxWronskianRatio D w v) (Finset.univ.sup fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k))
    with hM
  have hLeMaxOfLeLeftIdentity_5 : w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have hLeMaxOfLeLeftIdentity_3 : w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have mulBoundInProof : w (subringIdentity D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have constantCoeffEqAdd : w (subringIdentity D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (subringIdentity D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hDivLeIffIdentity_6 : w (v 1) / N ≤ 1 := (div_le_iff₀ hNpos).2 (by simpa using hle 1)
  have adjoinEqTop_14 : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (subringIdentity D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (subringIdentity D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, aevalInProof_81, hPowIdentity_11, ePImpl]
      field_simp
    exact e ▸ adjoinEqTop_14 1 3
  have matrixGt_3 : ∀ i : Fin 4, w (v i) = N → P * w (subringIdentity D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (subringIdentity D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, aevalInProof_81, hPowIdentity_11, hi, ePImpl]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl hDivLeIffIdentity_6
      _ ≤ M := by rw [mul_one]; exact adjoinEqTop_14 i 3
  have tb := matrixGt_3 0 hw0
  have algebraMapIdentity_3 := matrixGt_3 2 hw2Impl
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have s3Impl : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hPowEqBy_509 : P * w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 2) =
        P * w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [matrixIdentityEqToP, map_mul, map_pow, unfoldLeAntisymmEq_52, aevalInProof_81, Function.comp_apply, s1, s2, s3Impl,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have hPowEqBy_498 : P * w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : matrixIdentityEqToP D w S.δ0 v = P * w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [matrixIdentityEqToP, map_mul, map_pow, aevalInProof_81, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have existsSubalgebraIsAlgebraic : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ hPowEqBy_509 hPowEqBy_498) (hmax _ _ ta (hmax _ _ tb algebraMapIdentity_3))
  have hSubringIdentityIdentity_52 : ∀ z : F, subringIdentity D (-z) = subringIdentity D z := fun z => by simp [subringIdentity, neg_div_neg_eq]
  have hSizeEqBy_11 : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [hSubringIdentityIdentity_52, hSubringIdentityIdentity_52]
    exact max_le ((maxBound_163 D w S.δ0 (by simpa using S.subgroupEquivIdentity) two _ _ ha0 hb0Impl).trans
      (max_le hLeMaxOfLeLeftIdentity_5 (max_le mulBoundInProof constantCoeffEqAdd))) (max_le mulBoundInProof constantCoeffEqAdd)
  have isPrimeMemOrMem : ∀ δ q, prodMemF D δ q v = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [prodMemF, neg_div]
  have coneInProof_47 : ∀ δ q, prodMemF D δ q (v ∘ swap 0 2) = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [prodMemF, Function.comp_apply, s1, s2, s3Impl, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr hb0Impl)
  have hBd : w (prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) - prodMemF D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [coneInProof_47, coneInProof_47]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hSizeEqBy_11 2))
  have hB0 : w (prodMemF D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [coneInProof_47]
    exact (sizeBound_43 D w S.δ0 q0 hq0Impl.bound _ _).trans (pow_le_pow_left₀ zero_le hSizeEqBy_11 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have t3Impl : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have powEqMul : prodMemF D S.δ0 q0 (u ∘ τ) = prodMemF D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [coneInProof_47]
    unfold prodMemF
    rw [c1, c2, c3Impl, neg_div, neg_div]
    exact unfoldSymbolEq_2 D _ _ _ _
  have powEqMul_2 : prodMemF D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = prodMemF D S.δ0 q0 v := by
    rw [isPrimeMemOrMem]
    unfold prodMemF
    simp only [Function.comp_apply, t1, t2, t3Impl]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, c3Impl, neg_div, neg_div]
    exact unfoldSymbolEq_2 D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (arithmeticLevelSeven_10 D u hu τ) w S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl
  have hSwapApplyDef_12 : w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by rw [c3Impl, hAddEqBy_5, hPowIdentity_11]
  have hK' := (hK hSwapApplyDef_12).2
  rw [powEqMul, powEqMul_2, c0, c1, c2, c3Impl] at hK'
  have hSizeEqBy_9 : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [unfoldSymbolEq_10, Valuation.map_neg]
    exact max_le hLeMaxOfLeLeftIdentity_5 (max_le constantCoeffEqAdd mulBoundInProof)
  have hSizeEqBy_4 : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [unfoldSymbolEq_10, Valuation.map_neg]
    exact max_le hLeMaxOfLeLeftIdentity_3 (max_le sc mulBoundInProof)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * subringIdentity D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl hSizeEqBy_9
    · rw [hw2Impl]; exact mul_le_mul' le_rfl hSizeEqBy_4
    · rw [map_mul, hPowIdentity_11]; exact mul_le_mul' le_rfl mulBoundInProof
  have aevalPderiv_5 := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : gam D (u ∘ τ) - gam D v = 2 * (subringIdentity D (v 1) - subringIdentity D (v 0)) := by
    unfold gam
    rw [c0, c1, c2, c3Impl, subringIdentityIdentity_111 D _ _ (hvne 2) (hvne 0),
      subringIdentityIdentity_111 D _ _ (hvne 1) (hvne 3), subringIdentityIdentity_111 D _ _ (hvne 0) (hvne 1),
      subringIdentityIdentity_111 D _ _ (hvne 2) (hvne 3)]
    ring
  have hL : w (subringIdentity D (v 1) - subringIdentity D (v 0)) ≤ s := by
    have e : subringIdentity D (v 1) - subringIdentity D (v 0) = subringIdentity D (v 1 / v 3) - subringIdentity D (v 0 / v 3) := by
      rw [subringIdentityIdentity_111 D _ _ (hvne 1) (hvne 3), subringIdentityIdentity_111 D _ _ (hvne 0) (hvne 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le mulBoundInProof constantCoeffEqAdd)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → isUnitIffEval w u Y ≤ w 2 ^ 49 * Arithmetic.LevelSeven.dEqAdd D w S.δ0 u := by
    intro Y hY
    rw [hCardLeR]
    unfold isUnitIffEval
    rw [hprodImpl, ← hv0Impl]
    have e3Impl : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [e3Impl]
    have e4 : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [e4, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le existsSubalgebraIsAlgebraic 14)
  refine final _ ?_
  have hidImpl : prodMemF D S.δ0 q0 v / v 0 - (v 0 * prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      subringIdentity D (v 1 / v 3) * gam D v / v 2) =
      (v 0 ^ 2 * prodMemF D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * prodMemF D S.δ0 q0 v -
        v 2 * v 0 * subringIdentity D (v 1 / v 3) * gam D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) - prodMemF D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * prodMemF D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      subringIdentity D (v 1 / v 3) * (gam D (u ∘ τ) - gam D v) / v 2 := by
    have := hvne 0
    have := hvne 2
    field_simp
    ring
  rw [hidImpl]
  have k1Impl : w ((v 0 ^ 2 * prodMemF D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * prodMemF D S.δ0 q0 v -
      v 2 * v 0 * subringIdentity D (v 1 / v 3) * gam D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, hw2Impl]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right aevalPderiv_5 zero_le
      _ = _ := by field_simp
  have k2Impl : w ((prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) - prodMemF D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, hw2Impl]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' hBd le_rfl) zero_le
      _ = _ := by field_simp
  have k3 : w (2 * v 0 * prodMemF D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, hw2Impl]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have k4 : w (subringIdentity D (v 1 / v 3) * (gam D (u ∘ τ) - gam D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, hw2Impl]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' mulBoundInProof (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le k1Impl k2Impl)) k3)) k4)

theorem subringIdentityIdentity_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_173 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem unfoldSymbolEq_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring

theorem unfoldSymbolEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ h g = -jjImpl D δ g h := by
  unfold jjImpl symbol
  ring

theorem maxBound_135 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have hidImpl : jjImpl D δ (-x) (-y) = jjImpl D δ x y - (δ (-x) + δ x) / (2 * x) * subringIdentity D y +
      (δ (-y) + δ y) / (2 * y) * subringIdentity D x := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [hidImpl]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem sizeBound_33 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq1Impl : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (subringIdentity D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (subringIdentity D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold natDegreeIdentity
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hq1Impl g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hq1Impl h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem unfoldLeAntisymmEq_25 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : maxCoordinateValuation w (u ∘ π) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem unfoldEqInProof_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [unfoldLeAntisymmEq_25]
  rfl

theorem unfoldArithmeticEq_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ π) = maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [unfoldEqInProof_49]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [unfoldEqInProof_49] using this

theorem unfoldSubringIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [subringIdentityIdentity_44 D (hu i) (hu j), subringIdentityIdentity_44 D (hu j) (hu i),
    show u j * u i * (subringIdentity D (u j) - subringIdentity D (u i)) ^ 7 =
      -(u i * u j * (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem equivSumComp_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (π : Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem unfoldArithmeticLt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : pairedWronskianRatio D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at h
  rw [max_lt_iff, unfoldEqInProof_49, unfoldEqInProof_49, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := unfoldSubringIdentityEq_2 D w v hvImpl
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩⟩ | ⟨e1, ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩⟩ | ⟨e1, ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩⟩ <;>
    rw [e1, e2, e3Impl] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem powBoundInProof_989 (hS : EquivPermCondition_2) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (hz : pairedWronskianRatio D w b < maxWronskianRatio D w b) (h0 : w (b 0) = maxCoordinateValuation w b) (h01Impl : w (b 0 + b 1) = maxCoordinateValuation w b)
    (h23 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b) :
    maxWronskianRatio D w b ^ 14 ≤ dEqAdd D w δ b ∧ matrixIdentityEqToP D w δ b ^ 14 ≤ dEqAdd D w δ b := by
  have hNeInProof : maxCoordinateValuation w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have hscImpl : smallerPairValuationRatio w b = 1 := by
    unfold smallerPairValuationRatio; rw [h0, max_eq_left h1, h23, min_self, div_self hNeInProof]
  have valuationAlgebraMap_5 : ¬ CondSuccCondition D w b := fun h => absurd h.2.1 (by rw [h01Impl]; exact not_lt.mpr h1)
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ b = matrixIdentityEqToP D w δ b := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_neg valuationAlgebraMap_5, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hjs, hscImpl, h01Impl, div_self hNeInProof]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem prodLeR_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hv0Impl : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (hprodImpl : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [hprodImpl]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem prodLeR_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hv0Impl : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem powLeR_8 (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem maxLeR_5 (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem equivLePow_5 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (h1Impl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (h0Impl : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h3Impl : S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hRootNeValuation : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hvImpl : SubMatrixRelEqCases D (u ∘ σ) := equivSumComp_3 D hu σ
  have factInProof_2 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 hw2Impl S.subgroupEquivIdentity hq0Impl
  have hArithmeticEqLam : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) = dEqAdd D S.finsuppStrictBound S.δ0 u := factInProof_2.2.1 σ
  have hEquivIdentity_6 : maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) = maxWronskianRatio D S.finsuppStrictBound u := unfoldArithmeticEq_17 D S.finsuppStrictBound u σ
  have hnuImpl : ∀ E, isUnitIffEval S.finsuppStrictBound u E =
      (S.finsuppStrictBound (∏ i, (u ∘ σ) i) ^ 2 * S.finsuppStrictBound E ^ 7 / S.finsuppStrictBound ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold isUnitIffEval
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have hMaxIdentity_8 : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ pairedWronskianRatio D S.finsuppStrictBound ((u ∘ σ) ∘ ρ) < maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = toFunInvFun i u := by
        funext j; simp [toFunInvFun]
      rw [e, hEquivIdentity_6]; exact hi
  rw [hnuImpl, ← hArithmeticEqLam]
  clear hnuImpl hArithmeticEqLam hEquivIdentity_6 hz
  set v := u ∘ σ with hValuationPolynomial
  clear_value v
  have hvne := hvImpl.ne
  have hCNeAdd := hS K F D v hvImpl S.finsuppStrictBound S.δ0 q0 hw2Impl S.subgroupEquivIdentity hq0Impl
  have hEquivIdentity_17 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have coefficientNormReplace : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hEquivIdentity_15 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hEquivIdentity_11 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [prodMemF, gam, Function.comp_apply, hEquivIdentity_17, coefficientNormReplace, hEquivIdentity_15]
  set T := maxCoordinateValuation S.finsuppStrictBound v with hT
  have hTne : T ≠ 0 := by rw [← h0Impl]; exact (Valuation.ne_zero_iff _).mpr (hvne 0)
  have hLtOfLtOfLeIdentity : 0 < T := lt_of_le_of_ne zero_le (Ne.symm hTne)
  have hv1 : S.finsuppStrictBound (v 1) ≤ T := Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := hvImpl.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p3Impl : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : SubMatrixRelEqCases D (v ∘ π) := equivSumComp_3 D hvImpl π
  have ha3Impl : S.finsuppStrictBound ((v ∘ π) 3) = maxCoordinateValuation S.finsuppStrictBound (v ∘ π) := by
    rw [unfoldLeAntisymmEq_25, Function.comp_apply, p3Impl]; exact h3Impl
  have hEquivIdentity_22 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hEquivIdentity_23 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hEquivIdentity_20 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hEquivIdentity_26 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.finsuppStrictBound S.δ0 q0 hw2Impl S.subgroupEquivIdentity hq0Impl ha3Impl
  simp only [prodMemF, gam, Function.comp_apply, p0, p1, p2, p3Impl, hEquivIdentity_22, hEquivIdentity_23, hEquivIdentity_20, hEquivIdentity_26] at hK0 hK1
  rw [unfoldSymbolEq_12 D S.δ0 q0 (-v 0 / v 3),
    unfoldSymbolEq_12 D S.δ0 q0 (-v 2 / v 3)] at hK1
  have hP1Distinct : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hvne 1)) (hvne 3)
  have hP0Distinct : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hvne 0)) (hvne 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d (-v 1 / v 3) (-v 0 / v 3) hP1Distinct hP0Distinct
  have hBs := sizeBound_33 D S.finsuppStrictBound S.δ0 q0 hq0Impl.bound hP1Distinct hP0Distinct
  have hidImpl : natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        subringIdentity D (v 1 / v 3) * (subringIdentity D (v 0 / v 1) + subringIdentity D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * subringIdentity D (v 1 / v 3) * (subringIdentity D (v 2 / v 0) + subringIdentity D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (subringIdentity D (v 1 / v 3) * subringIdentity D (v 1 / v 0) / v 2) := by
    have hv0Impl := hvne 0
    have hSwapApplyDef_3 := hvne 1
    have hv2Impl := hvne 2
    have hOneIdentity_14 := hvne 3
    rw [subringIdentityIdentity_44 D (hvne 1) (hvne 3), subringIdentityIdentity_44 D (hvne 0) (hvne 1),
      subringIdentityIdentity_44 D (hvne 2) (hvne 3), subringIdentityIdentity_44 D (hvne 2) (hvne 0),
      subringIdentityIdentity_44 D (hvne 1) (hvne 0)]
    field_simp
    ring
  rw [hidImpl, h0Impl]
  set s1 := size D S.finsuppStrictBound S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.finsuppStrictBound S.δ0 (v 2 / v 3) (v 1 / v 3) with hs2Impl
  set hMap_26 := size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 0 / v 3) with hLamIdentity_3
  set Y := max (max s1 s2) (max hMap_26 (S.finsuppStrictBound (subringIdentity D (v 1 / v 0)))) with hY
  have hSubringIdentityEqLeMaxOfLeRight_2 : S.finsuppStrictBound (subringIdentity D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have hSubringIdentityEqLeMaxOfLeLeft : S.finsuppStrictBound (subringIdentity D (v 1 / v 3)) ≤ Y := hSubringIdentityEqLeMaxOfLeRight_2.trans (le_max_of_le_left (le_max_left _ _))
  have hLeMaxOfLeRightIdentity_2 : hMap_26 ≤ Y := le_max_of_le_right (le_max_left _ _)
  have hSubringIdentityEqLeMaxOfLeRight_6 : S.finsuppStrictBound (subringIdentity D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.finsuppStrictBound ((v 0 ^ 2 * natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * subringIdentity D (v 1 / v 3) * (subringIdentity D (v 2 / v 0) + subringIdentity D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (subringIdentity D (v 1 / v 3) * subringIdentity D (v 1 / v 0) / v 2)) ≤ S.finsuppStrictBound 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.finsuppStrictBound (v 0) * s1) (S.finsuppStrictBound (v 2) * s2))
          (S.finsuppStrictBound (v 3 * subringIdentity D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, h0Impl, h2', h3Impl]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right hSubringIdentityEqLeMaxOfLeLeft T
      rw [map_div₀, map_mul, map_pow, h0Impl, h2']
      calc _ ≤ S.finsuppStrictBound 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.finsuppStrictBound 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, h0Impl, h2']
      calc _ ≤ T * (S.finsuppStrictBound 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hLeMaxOfLeRightIdentity_2 2) _)) T) zero_le
        _ = S.finsuppStrictBound 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, h0Impl, h2']
      calc _ ≤ S.finsuppStrictBound 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le hLeMaxOfLeRightIdentity_2 2)) T) zero_le) _
        _ = S.finsuppStrictBound 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.finsuppStrictBound 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' hSubringIdentityEqLeMaxOfLeLeft hSubringIdentityEqLeMaxOfLeRight_6) zero_le) _
        _ = S.finsuppStrictBound 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have hPowEqPowIdentity_3 : (S.finsuppStrictBound (∏ i, v i) ^ 2 * (S.finsuppStrictBound 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.finsuppStrictBound 2 ^ 49 * (S.finsuppStrictBound (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [hPowEqPowIdentity_3]
  refine mul_le_mul_right ?_ _
  set LamAlgebraicNumbersCondition := jjImpl D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set NumberFieldIsCMCondition := jjImpl D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := unfoldSubringIdentityEq_2 D S.finsuppStrictBound v hvne
  obtain ⟨ρ, hρ, hNormIdentity_2⟩ := hMaxIdentity_8
  have hZModIdentity_6 := unfoldArithmeticLt D S.finsuppStrictBound v hvne ρ hρ _ hNormIdentity_2
  have hPerm_2 : ∀ π' : Perm (Fin 4), dEqAdd D S.finsuppStrictBound S.δ0 (v ∘ π') = dEqAdd D S.finsuppStrictBound S.δ0 v := hCNeAdd.2.1
  have hPowEqOdd : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have hCardLeR : maxWronskianRatio D S.finsuppStrictBound v ^ 14 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v ∧
      ((S.finsuppStrictBound ((∏ i, v i) * LamAlgebraicNumbersCondition ^ 7) / T ^ 4) ^ 14 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v ∨
        (S.finsuppStrictBound ((∏ i, v i) * NumberFieldIsCMCondition ^ 7) / T ^ 4) ^ 14 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v) := by
    rcases hZModIdentity_6 with hZImpl | hZImpl | hZImpl
    ·
      have hs : S.finsuppStrictBound (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h0Impl) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hHmemTIdentity : S.finsuppStrictBound (v 1) = T := by
          by_contra hNeInProof
          have hlt1 : S.finsuppStrictBound (v 1) < S.finsuppStrictBound (v 0) := by rw [h0Impl]; exact lt_of_le_of_ne hv1 hNeInProof
          rw [Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hlt1, h0Impl] at hlt
          exact lt_irrefl _ hlt
        apply h1Impl 0
        have etaleLam : toFunInvFun 0 v = v := by funext j; simp [toFunInvFun]
        rw [etaleLam]
        refine ⟨?_, by rw [hHmemTIdentity]; exact hlt, by rw [h3Impl]; exact hlt⟩
        unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact max_lt hZImpl.1 hZImpl.2
      obtain ⟨hep, hjk⟩ := powBoundInProof_989 hS D v hvImpl S.finsuppStrictBound S.δ0 q0 hw2Impl S.subgroupEquivIdentity hq0Impl
        (by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact max_lt hZImpl.1 hZImpl.2) h0Impl hs
        (by rw [h2', h3Impl, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound ((∏ i, v i) * NumberFieldIsCMCondition ^ 7) / T ^ 4 := by
        unfold matrixIdentityEqToP
        rw [unfoldSymbolEq, hPowEqOdd, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s3Impl : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.finsuppStrictBound (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h0Impl)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply h1Impl 1
        have etaleLam : toFunInvFun 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [etaleLam]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [unfoldEqInProof_49, unfoldEqInProof_49, unfoldArithmeticEq_17, s0, s1', s2', s3Impl]
          exact max_lt hZImpl.1 hZImpl.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', s3Impl]; rw [h3Impl]; exact hlt
      obtain ⟨hep, hjk⟩ := powBoundInProof_989 hS D (v ∘ π) ha S.finsuppStrictBound S.δ0 q0 hw2Impl S.subgroupEquivIdentity hq0Impl
        (by
          unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [unfoldEqInProof_49, unfoldEqInProof_49, unfoldArithmeticEq_17, p0, p1, p2, p3Impl,
            hpp 2 0]
          exact max_lt hZImpl.1 hZImpl.2)
        (by rw [unfoldLeAntisymmEq_25, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [unfoldLeAntisymmEq_25, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, p3Impl]; rw [unfoldLeAntisymmEq_25, h3Impl]
            exact max_eq_right hv1)
      rw [unfoldArithmeticEq_17, hPerm_2] at hep
      rw [hPerm_2] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (v ∘ π) = S.finsuppStrictBound ((∏ i, v i) * LamAlgebraicNumbersCondition ^ 7) / T ^ 4 := by
        unfold matrixIdentityEqToP
        simp only [Function.comp_apply, p1, p2, p3Impl]
        rw [unfoldLeAntisymmEq_25, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s3Impl : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have e12Impl : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.finsuppStrictBound (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq h0Impl)
          (le_of_eq h3Impl))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hHmemTIdentity : S.finsuppStrictBound (v 1) = T := by
          by_contra hNeInProof
          have hlt1 : S.finsuppStrictBound (v 1) < S.finsuppStrictBound (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 hNeInProof
          have := Valuation.map_add_eq_of_lt_right S.finsuppStrictBound hlt1
          rw [e12Impl, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply h1Impl 2
        have etaleLam : toFunInvFun 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [etaleLam]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [unfoldEqInProof_49, unfoldEqInProof_49, unfoldArithmeticEq_17, s0, s1', s2', s3Impl,
            hpp 2 1]
          exact max_lt hZImpl.1 hZImpl.2
        · simp only [Function.comp_apply, s0, s1']; rw [h3Impl]; exact hlt
        · simp only [Function.comp_apply, s0, s1', s3Impl]; rw [hHmemTIdentity]; exact hlt
      have hs' : S.finsuppStrictBound (v 2 + v 1) = T := by
        rw [add_comm, e12Impl, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := powBoundInProof_989 hS D (v ∘ Equiv.swap 0 2)
        (equivSumComp_3 D hvImpl _) S.finsuppStrictBound S.δ0 q0 hw2Impl S.subgroupEquivIdentity hq0Impl
        (by
          unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [unfoldEqInProof_49, unfoldEqInProof_49, unfoldArithmeticEq_17, hEquivIdentity_11, hEquivIdentity_17, coefficientNormReplace, hEquivIdentity_15,
            hpp 2 1]
          exact max_lt hZImpl.2 hZImpl.1)
        (by rw [unfoldLeAntisymmEq_25, Function.comp_apply, hEquivIdentity_11]; exact h2')
        (by simp only [Function.comp_apply, hEquivIdentity_11, hEquivIdentity_17]; rw [unfoldLeAntisymmEq_25]; exact hs')
        (by simp only [Function.comp_apply, coefficientNormReplace, hEquivIdentity_15]; rw [unfoldLeAntisymmEq_25, h0Impl, h3Impl, max_self])
      rw [unfoldArithmeticEq_17, hPerm_2] at hep
      rw [hPerm_2] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (v ∘ Equiv.swap 0 2) = S.finsuppStrictBound ((∏ i, v i) * LamAlgebraicNumbersCondition ^ 7) / T ^ 4 := by
        unfold matrixIdentityEqToP
        simp only [Function.comp_apply, hEquivIdentity_17, coefficientNormReplace, hEquivIdentity_15]
        rw [unfoldLeAntisymmEq_25, Equiv.prod_comp, unfoldSymbolEq, hPowEqOdd, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := hCardLeR
  have hv0Impl := hvne 0
  have hProdEqPow_3 : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.finsuppStrictBound c ≤ 1 → (S.finsuppStrictBound (∏ i, v i) ^ 2 * (S.finsuppStrictBound (subringIdentity D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        dEqAdd D S.finsuppStrictBound S.δ0 v := fun i j c hp hc =>
    prodLeR_3 S.finsuppStrictBound v hv0Impl T h0Impl i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.finsuppStrictBound x ≤ 1 → S.finsuppStrictBound (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have subalgebraSubmoduleMatrix := hProdEqPow_3 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', h0Impl, div_self hTne]))
  have hProdUnivFourIdentity := hProdEqPow_3 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', h0Impl, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 hTne)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have subgroupEquiv_10 := hProdEqPow_3 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h0Impl, div_le_one₀ hLtOfLtOfLeIdentity]; exact hv1))
  have hGBound := hProdEqPow_3 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', h3Impl, h0Impl, ← sq,
      div_self (pow_ne_zero 2 hTne)]))
  have idealIdentity := powLeR_8 (S.finsuppStrictBound (∏ i, v i)) T (dEqAdd D S.finsuppStrictBound S.δ0 v)
  have mvPolynomialInProof_10 := maxLeR_5 (S.finsuppStrictBound (∏ i, v i)) T (dEqAdd D S.finsuppStrictBound S.δ0 v)
  have hMulLeMulOfNonnegRightIdentity_33 : S.finsuppStrictBound (v 0 * LamAlgebraicNumbersCondition + v 2 * NumberFieldIsCMCondition) ≤ S.finsuppStrictBound (v 3 * subringIdentity D (v 1 / v 3)) := hK0
  have hPowEqDivNonneg : S.finsuppStrictBound LamAlgebraicNumbersCondition ≤ max (S.finsuppStrictBound NumberFieldIsCMCondition) (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) := by
    have h : S.finsuppStrictBound (v 0 * LamAlgebraicNumbersCondition) ≤ max (S.finsuppStrictBound (v 3 * subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (v 2 * NumberFieldIsCMCondition)) := by
      rw [show v 0 * LamAlgebraicNumbersCondition = (v 0 * LamAlgebraicNumbersCondition + v 2 * NumberFieldIsCMCondition) - v 2 * NumberFieldIsCMCondition by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max hMulLeMulOfNonnegRightIdentity_33 le_rfl)
    rw [map_mul, map_mul, map_mul, h0Impl, h2', h3Impl] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ hLtOfLtOfLeIdentity).mp h'
  have hMaxEqBy_18 : S.finsuppStrictBound NumberFieldIsCMCondition ≤ max (S.finsuppStrictBound LamAlgebraicNumbersCondition) (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) := by
    have h : S.finsuppStrictBound (v 2 * NumberFieldIsCMCondition) ≤ max (S.finsuppStrictBound (v 3 * subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (v 0 * LamAlgebraicNumbersCondition)) := by
      rw [show v 2 * NumberFieldIsCMCondition = (v 0 * LamAlgebraicNumbersCondition + v 2 * NumberFieldIsCMCondition) - v 0 * LamAlgebraicNumbersCondition by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max hMulLeMulOfNonnegRightIdentity_33 le_rfl)
    rw [map_mul, map_mul, map_mul, h0Impl, h2', h3Impl] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ hLtOfLtOfLeIdentity).mp h'
  have minSqrt : (S.finsuppStrictBound (∏ i, v i) ^ 2 * (S.finsuppStrictBound LamAlgebraicNumbersCondition ^ 2 / T) ^ 7 / T) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v ∧
      (S.finsuppStrictBound (∏ i, v i) ^ 2 * (S.finsuppStrictBound NumberFieldIsCMCondition ^ 2 / T) ^ 7 / T) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v := by
    rcases hjk with h | h
    · have g1 := prodLeR_2 S.finsuppStrictBound v hv0Impl T h0Impl LamAlgebraicNumbersCondition _ h
      exact ⟨g1, idealIdentity _ _ hMaxEqBy_18 (mvPolynomialInProof_10 _ _ g1 subalgebraSubmoduleMatrix)⟩
    · have g2 := prodLeR_2 S.finsuppStrictBound v hv0Impl T h0Impl NumberFieldIsCMCondition _ h
      exact ⟨idealIdentity _ _ hPowEqDivNonneg (mvPolynomialInProof_10 _ _ g2 subalgebraSubmoduleMatrix), g2⟩
  have valuationEqOne_58 : (S.finsuppStrictBound (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v :=
    mvPolynomialInProof_10 _ _ minSqrt.1 (mvPolynomialInProof_10 _ _ hProdUnivFourIdentity subalgebraSubmoduleMatrix)
  have insertMulIdentityEq : (S.finsuppStrictBound (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v :=
    mvPolynomialInProof_10 _ _ minSqrt.2 (mvPolynomialInProof_10 _ _ subgroupEquiv_10 subalgebraSubmoduleMatrix)
  have hProdEqBy_8 : (S.finsuppStrictBound (∏ i, v i) ^ 2 * (hMap_26 ^ 2 / T) ^ 7 / T) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v := by
    have e3Impl : hMap_26 = max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
      rw [hLamIdentity_3]; unfold size
      rw [neg_div, neg_div, subringIdentityIdentity_173, subringIdentityIdentity_173]
    have hj := maxBound_135 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity hRootNeValuation (div_ne_zero (hvne 1) (hvne 3))
      (div_ne_zero (hvne 0) (hvne 3))
    rw [unfoldSymbolEq D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [e3Impl]
    exact mvPolynomialInProof_10 _ _ (idealIdentity _ _ hj (mvPolynomialInProof_10 _ _ minSqrt.1 (mvPolynomialInProof_10 _ _ subalgebraSubmoduleMatrix hProdUnivFourIdentity))) (mvPolynomialInProof_10 _ _ subalgebraSubmoduleMatrix hProdUnivFourIdentity)
  exact mvPolynomialInProof_10 _ _ (mvPolynomialInProof_10 _ _ valuationEqOne_58 insertMulIdentityEq) (mvPolynomialInProof_10 _ _ hProdEqBy_8 hGBound)

theorem equivSumComp_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : SubMatrixRelEqCases D u) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem maxBound_67 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (jjImpl D δ (-g) h) ≤ max (w (jjImpl D δ g h)) (w (subringIdentity D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : jjImpl D δ (-g) h = jjImpl D δ g h + (-(δ (-g) + δ g) / (2 * g)) * subringIdentity D h := by
    simp only [jjImpl, symbol, subringIdentity, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have hNeInProof : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr hNeInProof)]
  exact he

theorem divLeDivIffZeroLtIffLe {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem powBoundInProof_1603 (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (divLeDivIffZeroLtIffLe (pow_ne_zero 8 hx) (by gcongr)) 7

theorem powBoundInProof_1343 (P a x N : Γ) (hx : x ≠ 0) (hxNImpl : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem powLeMin_6 (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem powIdentity_610 (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem powBoundInProof_1885 (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem gamLePow (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : CondSuccCondition D (S.w d) (u ∘ σ)) (h1Impl : CondSuccCondition D S.finsuppStrictBound (u ∘ σ)) :
    isUnitIffEval S.finsuppStrictBound u ((gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hvImpl : SubMatrixRelEqCases D (u ∘ σ) := equivSumComp_9 D u σ hu
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u = maxNonnegative_2 D S.finsuppStrictBound S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl).2.1 σ]
    exact (hS K F D (u ∘ σ) hvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl).2.2 h1Impl.1
  have hDifferentiableAtIdentity := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d
  have hprodImpl : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.subgroupEquivIdentity
  rw [hCardLeR]
  unfold isUnitIffEval
  rw [hprodImpl, hu0]
  clear hprodImpl hu0 hCardLeR h1
  generalize u ∘ σ = v at hvImpl h1Impl ⊢
  obtain ⟨hnn, hs1, hEquivIdentity⟩ := h1Impl
  have hNeInProof : ∀ i, v i ≠ 0 := hvImpl.ne
  have hv0Impl := hNeInProof 0
  have hv1 := hNeInProof 1
  have hOneIdentity_14 := hNeInProof 3
  have hw : ∀ i, S.finsuppStrictBound (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have h01Impl : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := hvImpl.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.finsuppStrictBound (v 1) = S.finsuppStrictBound (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.finsuppStrictBound (v 3) = S.finsuppStrictBound (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have hb0Impl : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero h01Impl (hNeInProof 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNeInProof 1)) (hNeInProof 3)
  have hwb : S.finsuppStrictBound ((v 0 + v 1) / v 3) = S.finsuppStrictBound (v 0 + v 1) / S.finsuppStrictBound (v 2) := by rw [map_div₀, hy]
  have hb1 : S.finsuppStrictBound ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact hEquivIdentity
  have h1b : S.finsuppStrictBound (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [gam_3]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := hDifferentiableAtIdentity _ _ hU hb0Impl
  rw [Valuation.map_sub_swap] at hΔ
  have hXLeMax : S.finsuppStrictBound (gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0) ≤
      S.finsuppStrictBound 2 * (S.finsuppStrictBound ((v 0 + v 1) / v 3) *
        size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.finsuppStrictBound (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply divLeDivIffZeroLtIffLe (hw 0)
    calc S.finsuppStrictBound ((v 0 + v 1) / v 3) ^ 2 * S.finsuppStrictBound (natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.finsuppStrictBound ((v 0 + v 1) / v 3) ^ 2 *
          (S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : subringIdentity D (-(v 1 / v 3)) = subringIdentity D (v 1 / v 3) := by
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hSubringIdentityIdentity_7 : S.finsuppStrictBound ((v 0 + v 1) / v 3) * S.finsuppStrictBound (subringIdentity D ((v 0 + v 1) / v 3)) =
      S.finsuppStrictBound (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [subringIdentity]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hb0Impl, mul_one]
  have hjn := maxBound_67 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (hNeInProof 1) (hNeInProof 3)) hb0Impl ofMulPow_2
  have hTleImpl : S.finsuppStrictBound ((v 0 + v 1) / v 3) * size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.finsuppStrictBound ((v 0 + v 1) / v 3 * jjImpl D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.finsuppStrictBound ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.finsuppStrictBound ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← hSubringIdentityIdentity_7]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have hNle : ∀ i, S.finsuppStrictBound (v i) ≤ maxCoordinateValuation S.finsuppStrictBound v := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation S.finsuppStrictBound v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (hNle 0))
  have hNBound_5 : (maxCoordinateValuation S.finsuppStrictBound v = S.finsuppStrictBound (v 0) ∧ S.finsuppStrictBound (v 2) ≤ S.finsuppStrictBound (v 0)) ∨
      (maxCoordinateValuation S.finsuppStrictBound v = S.finsuppStrictBound (v 2) ∧ S.finsuppStrictBound (v 0) ≤ S.finsuppStrictBound (v 2)) := by
    have hgeImpl : maxCoordinateValuation S.finsuppStrictBound v ≤ max (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) := by
      unfold maxCoordinateValuation; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (hgeImpl.trans (max_eq_right h).le) (hNle 2), h⟩
    · exact Or.inl ⟨le_antisymm (hgeImpl.trans (max_eq_left h).le) (hNle 0), h⟩
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound v = min (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) / maxCoordinateValuation S.finsuppStrictBound v := by
    unfold smallerPairValuationRatio; rw [hx, hy, max_self, max_self]
  have hScNeZero : smallerPairValuationRatio S.finsuppStrictBound v ≠ 0 := by
    rw [hscImpl]; refine div_ne_zero ?_ inlInr
    rcases min_choice (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : maxNonnegative D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound ((∏ i, v i) * nonnegativeMaxNonnegative D S.δ0 v ^ 7) * maxCoordinateValuation S.finsuppStrictBound v ^ 3 := by
    unfold maxNonnegative; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, hEquivIdentity⟩ h)]
  have hpp : ∀ i j, pp D S.finsuppStrictBound v i j ≤ maxWronskianRatio D S.finsuppStrictBound v := fun i j => by
    unfold maxWronskianRatio; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hZ1 : (maxWronskianRatio D S.finsuppStrictBound v * pairedWronskianRatio D S.finsuppStrictBound v) ^ 7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    unfold maxNonnegative_2; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.finsuppStrictBound (v 0 + v 1) / maxCoordinateValuation S.finsuppStrictBound v) ^ 7 * maxWronskianRatio D S.finsuppStrictBound v ^ 2 / smallerPairValuationRatio S.finsuppStrictBound v ^ 5) ^ 7 ≤
      maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    unfold maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
  have hPowEqLeSelfPow : maxNonnegative D S.finsuppStrictBound S.δ0 v ^ 14 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    unfold maxNonnegative_2; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ pairedWronskianRatio D S.finsuppStrictBound v → (a ^ 2) ^ 7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) hZ1
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.finsuppStrictBound (∏ i, v i) = S.finsuppStrictBound (v 0) * S.finsuppStrictBound (v 0) * S.finsuppStrictBound (v 2) * S.finsuppStrictBound (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have hF1Impl : (S.finsuppStrictBound (∏ i, v i) ^ 2 * S.finsuppStrictBound ((v 0 + v 1) / v 3 *
      jjImpl D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.finsuppStrictBound (v 0) ^ 8) ^ 7 ≤
      maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * jjImpl D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        nonnegativeMaxNonnegative D S.δ0 v * v 1 := by
      have h1 := hNeInProof 1
      have h3 := hNeInProof 3
      unfold nonnegativeMaxNonnegative; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (powBoundInProof_1343 _ _ _ _ (hw 0) (hNle 0)) 7) (le_trans ?_ hPowEqLeSelfPow)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have hMap_2 : (S.finsuppStrictBound (∏ i, v i) ^ 2 * S.finsuppStrictBound ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3)) ^ 14 /
      S.finsuppStrictBound (v 0) ^ 8) ^ 7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (powLeMin_6 _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact hEquivIdentity.le) hNBound_5) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [hscImpl]
    apply divLeDivIffZeroLtIffLe (by rw [← hscImpl]; exact pow_ne_zero 5 hScNeZero)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have hmapSpan : (S.finsuppStrictBound (∏ i, v i) ^ 2 * S.finsuppStrictBound (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.finsuppStrictBound (v 0) ^ 8) ^ 7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    rcases hNBound_5 with ⟨isIntegralInProof_183, hyx⟩ | ⟨indepInProof_45, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self hOneIdentity_14]; ring
      have e3Impl : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.finsuppStrictBound (subringIdentity D (v 2 / v 3)) = S.finsuppStrictBound (D ((v 0 + v 1) / v 3)) := by
        unfold subringIdentity
        rw [map_div₀ S.finsuppStrictBound, e3Impl, Valuation.map_neg, map_div₀ S.finsuppStrictBound (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.finsuppStrictBound v 2 3 ≤ pairedWronskianRatio D S.finsuppStrictBound v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, isIntegralInProof_183] at h23
      rw [hP, powIdentity_610 _ _ _ (hw 0)]
      exact hsq _ h23
    · have e4 : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold subringIdentity; field_simp
      have hle := Valuation.map_add S.finsuppStrictBound (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3))
      rw [← e4] at hle
      refine le_trans (powBoundInProof_1603 _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.finsuppStrictBound (v 1 / v 3 * D (v 0 / v 1)))
        (S.finsuppStrictBound ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.finsuppStrictBound (subringIdentity D (v 0 / v 1)) = S.finsuppStrictBound (D (v 0 / v 1)) := by
          unfold subringIdentity
          rw [map_div₀ S.finsuppStrictBound (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.finsuppStrictBound (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have hMapDivIdentity : pp D S.finsuppStrictBound v 0 1 ≤ pairedWronskianRatio D S.finsuppStrictBound v := le_max_left _ _
        unfold pp at hMapDivIdentity
        rw [map_mul, map_mul, map_pow, hx, ho, indepInProof_45] at hMapDivIdentity
        rw [map_mul, map_div₀ S.finsuppStrictBound (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (powBoundInProof_1885 _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ hMapDivIdentity)
      · exact hMap_2
  calc _ = (S.finsuppStrictBound (∏ i, v i) ^ 2 * S.finsuppStrictBound (gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0) ^ 7 /
        S.finsuppStrictBound (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.finsuppStrictBound (∏ i, v i) ^ 2 * (S.finsuppStrictBound 2 * (S.finsuppStrictBound ((v 0 + v 1) / v 3) *
        size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.finsuppStrictBound (v 0)) ^ 7 /
        S.finsuppStrictBound (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply divLeDivIffZeroLtIffLe (hw 0)
      gcongr
    _ = S.finsuppStrictBound 2 ^ 49 * (S.finsuppStrictBound (∏ i, v i) ^ 2 * (S.finsuppStrictBound ((v 0 + v 1) / v 3) *
        size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.finsuppStrictBound (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.finsuppStrictBound 2 ^ 49 * maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
      gcongr
      refine le_trans (powBoundInProof_1603 _ _ _ _ (hw 0) hTleImpl) ?_
      rcases max_choice (S.finsuppStrictBound ((v 0 + v 1) / v 3 * jjImpl D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.finsuppStrictBound ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact hF1Impl
      · rcases max_choice (S.finsuppStrictBound ((v 0 + v 1) / v 3 * subringIdentity D (v 1 / v 3)))
          (S.finsuppStrictBound (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact hMap_2
        · exact hmapSpan

theorem xLeY_34 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : primrecSucc x = 0) (hy : primrecSucc y = 0)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [logLeNatAbs, primrecSucc, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem withZeroNeZeroIffExistsLe_3 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [logLeNatAbs, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem neZeroIffSizeLe_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.finsuppStrictBound x ≤ S.finsuppStrictBound y := by
  apply xLeY_34 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy) (S.hPrimrecSuccEqZero x)
      (S.hPrimrecSuccEqZero y)
  rw [← S.size d x, ← S.size d y]
  exact withZeroNeZeroIffExistsLe_3 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem neZeroIffSizeEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.finsuppStrictBound x = S.finsuppStrictBound y := by
  have hx0 := (S.finsuppStrictBound).ne_zero_iff.mpr hx
  have hy0 := (S.finsuppStrictBound).ne_zero_iff.mpr hy
  have hl : logLeNatAbs (S.finsuppStrictBound x) = logLeNatAbs (S.finsuppStrictBound y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (xLeY_34 hx0 hy0 (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) hl.le)
    (xLeY_34 hy0 hx0 (S.hPrimrecSuccEqZero y) (S.hPrimrecSuccEqZero x) hl.ge)

theorem equivSumComp_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem addIdentity_1013 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {v : Fin 4 → F} (hvImpl : SubMatrixRelEqCases D v) (h : CondSuccCondition D (S.w d) v) :
    S.finsuppStrictBound (v 0 + v 1) ≤ S.finsuppStrictBound (v 3) ∧ S.finsuppStrictBound (v 2) = S.finsuppStrictBound (v 3) ∧ S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1) := by
  obtain ⟨_, h01Impl, hAddNeZero_2⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have hMapDivIdentity : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  refine ⟨neZeroIffSizeLe_2 S d hMapDivIdentity (hvImpl.ne 3) hAddNeZero_2, ?_, ?_⟩
  · apply neZeroIffSizeEq_2 S d (hvImpl.ne 2) (hvImpl.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply neZeroIffSizeEq_2 S d (hvImpl.ne 0) (hvImpl.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right h01Impl]

theorem exfalsoValuationLe {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.finsuppStrictBound x ≤ S.finsuppStrictBound y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply xLeY_34 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy) (S.hPrimrecSuccEqZero x)
      (S.hPrimrecSuccEqZero y)
  rw [← S.size d x, ← S.size d y]
  exact withZeroNeZeroIffExistsLe_3 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem castOfNatMulOneLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have hd0Impl : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, hd0Impl]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem unfoldSymbolEq_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol; ring

theorem mulLeSubringIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw2Impl : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have hMem_25 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ hw2Impl,
    div_mul_eq_mul_div, div_le_iff₀ hMem_25, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (subringIdentity D h) ≤ w 2 * (w g * w g') * w (subringIdentity D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem subringIdentityBound_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) ∧ w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
  have hw2Impl : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := castOfNatMulOneLe ap
  have e1 : jjImpl D δ 1 h = δ 1 * subringIdentity D h / 2 := by
    unfold jjImpl symbol subringIdentity; rw [Derivation.map_one_eq_zero]; ring
  have em : jjImpl D δ (-1) h = -(δ (-1) * subringIdentity D h / 2) := by
    unfold jjImpl symbol subringIdentity; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ hw2Impl]
    calc w (δ 1) * w (subringIdentity D h) ≤ w 2 * w (subringIdentity D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ hw2Impl]
    calc w (δ (-1)) * w (subringIdentity D h) ≤ w 2 * w (subringIdentity D h) := by gcongr
      _ = _ := by ac_rfl

theorem subringIdentityIdentity_74 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity; rw [map_neg, neg_div_neg_eq]

theorem subLeMax_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (jjImpl D δ (-x) (-y) - jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := mulLeSubringIdentity_3 D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (subringIdentityBound_29 D ap h2 (-y)).2
  have a3 := mulLeSubringIdentity_3 D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have a4Impl := (subringIdentityBound_29 D ap h2 x).2
  rw [subringIdentityIdentity_74] at a1 a2
  have e : jjImpl D δ (-x) (-y) - jjImpl D δ x y = (jjImpl D δ (-1 * x) (-y) - jjImpl D δ (-1) (-y) - jjImpl D δ x
      (-y)) +
      jjImpl D δ (-1) (-y) - (jjImpl D δ (-1 * y) x - jjImpl D δ (-1) x - jjImpl D δ y x) - jjImpl D δ (-1) x := by
    rw [unfoldSymbolEq_8 D δ x (-y), unfoldSymbolEq_8 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a4Impl.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem addLeMax_42 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (jjImpl D δ x⁻¹ (y * x⁻¹) + jjImpl D δ x y) ≤ max (w (subringIdentity D x)) (w (subringIdentity D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := mulLeSubringIdentity_3 D ap h2 hx hxi hz
  have a2 := (subringIdentityBound_29 D ap h2 (y * x⁻¹)).1
  have a3 := mulLeSubringIdentity_3 D ap h2 hy hxi hx
  have a4Impl := mulLeSubringIdentity_3 D ap h2 hx hxi hx
  have ackBound_2 := (subringIdentityBound_29 D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 a4Impl
  have hs : jjImpl D δ x x = 0 := by unfold jjImpl symbol; ring
  have e : jjImpl D δ x⁻¹ (y * x⁻¹) + jjImpl D δ x y = -(jjImpl D δ 1 (y * x⁻¹) - jjImpl D δ x (y * x⁻¹) - jjImpl D δ
      x⁻¹ (y * x⁻¹))
      + jjImpl D δ 1 (y * x⁻¹) + (jjImpl D δ (y * x⁻¹) x - jjImpl D δ y x - jjImpl D δ x⁻¹ x)
      - (jjImpl D δ 1 x - jjImpl D δ x x - jjImpl D δ x⁻¹ x) + jjImpl D δ 1 x := by
    rw [unfoldSymbolEq_8 D δ x (y * x⁻¹), unfoldSymbolEq_8 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (ackBound_2.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a4Impl.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem subLeMax_35 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have submoduleGt_4 := hφ h
  simp only [Nat.cast_ofNat] at eg submoduleGt_4
  have e : jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * subringIdentity D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * subringIdentity D g /
          2 := by
    unfold jjImpl symbol subringIdentity; field_simp; ring
  have hw2Impl : (0 : Γ) < S.finsuppStrictBound 2 := zero_lt_iff.mpr ((S.finsuppStrictBound.ne_zero_iff).mpr h2)
  have hMem_25 : (0 : Γ) < S.finsuppStrictBound g := zero_lt_iff.mpr ((S.finsuppStrictBound.ne_zero_iff).mpr hg)
  have derivationInProof_133 : (0 : Γ) < S.finsuppStrictBound h := zero_lt_iff.mpr ((S.finsuppStrictBound.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ hw2Impl,
        div_mul_eq_mul_div,
      div_le_iff₀ hMem_25]
    calc S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) * S.finsuppStrictBound (subringIdentity D h) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g * S.finsuppStrictBound (subringIdentity D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ hw2Impl,
        div_mul_eq_mul_div,
      div_le_iff₀ derivationInProof_133]
    calc S.finsuppStrictBound (S.δ d h - S.δ0 h - φ * D h) * S.finsuppStrictBound (subringIdentity D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound h * S.finsuppStrictBound (subringIdentity D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem gamLeSize (hA : AlgImpl) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0)
    (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v)
    (hn : CondSuccCondition D (S.w d) v) (ofMulPow_2 : (2 : F) ≠ 0) :
    S.finsuppStrictBound (prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v) ≤
      S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have valuationAlgebraMap_5 := addIdentity_1013 S d hvImpl hn
  set b := (v 0 + v 1) / v 3 with hBEqMatrix
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl.eq
  have h3 := hvImpl.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [hBEqMatrix]; field_simp; linear_combination -hs
  have hU0Impl : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (hvImpl.ne 1)) h3
  have hb0Impl : b ≠ 0 := div_ne_zero (hvImpl.off 0 1 (by decide)) h3
  have hAddNeDivNeZero : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (hvImpl.ne 2)) h3
  obtain ⟨_, h01Impl, hAddNeZero_2⟩ := hn
  have hZeroLtIffIdentity_8 : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have hbdImpl : S.w d b ≤ 1 := by
    rw [hBEqMatrix, Valuation.map_div, div_le_iff₀ hZeroLtIffIdentity_8, one_mul]; exact hAddNeZero_2.le
  have hAddEqValuation_7 : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have hAddIdentity_316 : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, hAddEqValuation_7, div_self hZeroLtIffIdentity_8.ne']
  have h1b : S.finsuppStrictBound (1 + b) = 1 := by
    have hNeZeroIffDistinct_6 : S.finsuppStrictBound (v 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, valuationAlgebraMap_5.2.1, div_self hNeZeroIffDistinct_6]
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2InProof_3 : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := exfalsoValuationLe S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) h2InProof_3 (S.ap d) (hq d) U b U hU0Impl hb0Impl
      hU0Impl).2.2.2 hbdImpl hAddIdentity_316
  have hDifferentiableAtIdentity := hA.2.2.2 K F D u hu S q0 q hB hq0Impl hq d U (1 + b) hU0Impl hAddNeDivNeZero
  rw [e1]
  set s := size D S.finsuppStrictBound S.δ0 U (1 + b) with hsdef
  have hSubringIdentityEqLeMaxOfLeRight : S.finsuppStrictBound (subringIdentity D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * natDegreeIdentity D (S.δ d) (q d) U (1 + b) - b ^ 2 * natDegreeIdentity D (S.δ d) (q d) U b -
    b * subringIdentity D U * (subringIdentity D b - subringIdentity D U) with hXIdentity_2
  have hN : S.finsuppStrictBound N ≤ S.finsuppStrictBound 2 * s ^ 2 := by
    by_cases hM : S.w d (jjImpl D (S.δ d) U (1 + b)) ≤ S.w d (subringIdentity D U)
    · rw [max_eq_right hM] at hL
      have ht := exfalsoValuationLe S d (x := N) (y := 2 * subringIdentity D U * subringIdentity D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := exfalsoValuationLe S d (x := N) (y := 2 * jjImpl D (S.δ d) U (1 + b) * subringIdentity D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.finsuppStrictBound (jjImpl D (S.δ d) U (1 + b)) ≤ s := by
        have e : jjImpl D (S.δ d) U (1 + b) = (jjImpl D (S.δ d) U (1 + b) - jjImpl D S.δ0 U (1 + b)) + jjImpl D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (subLeMax_35 S d ofMulPow_2 hU0Impl hAddNeDivNeZero).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v =
      -(natDegreeIdentity D (S.δ d) (q d) U (1 + b) - natDegreeIdentity D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have hEquivIdentity_14 : prodMemF D S.δ0 q0 v = natDegreeIdentity D S.δ0 q0 U (1 + b) := by unfold prodMemF; rw [e1]
    have hGamIdentity_13 : gam_3 D (S.δ d) (q d) v =
        (b ^ 2 * natDegreeIdentity D (S.δ d) (q d) U b + b * subringIdentity D U * (subringIdentity D b - subringIdentity D U)) / (1 + b) ^ 2 := rfl
    rw [hEquivIdentity_14, hGamIdentity_13, hXIdentity_2]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact hDifferentiableAtIdentity
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem unfoldLeAntisymmEq_6 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    maxCoordinateValuation w (v ∘ τ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem unfoldLeAntisymmEq_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : maxWronskianRatio D w (v ∘ τ) = maxWronskianRatio D w v := by
  unfold maxWronskianRatio pp
  rw [unfoldLeAntisymmEq_6]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * subringIdentity D (v c.1 / v c.2) ^ 7) / maxCoordinateValuation w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * subringIdentity D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        maxCoordinateValuation w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem subringIdentityEqPow_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (hvImpl : ∀ i, v i ≠ 0) (h0 : w (v 0) = maxCoordinateValuation w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * subringIdentity D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have h00Impl := hvImpl 0
  have e : (v 0 * v i * v j * v k) ^ 2 * subringIdentity D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * subringIdentity D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem prodEqPow_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (hvImpl : ∀ i, v i ≠ 0) (h0 : w (v 0) = maxCoordinateValuation w v) :
    w ((∏ i, v i) ^ 2 * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = matrixIdentityEqToP D w δ v ^ 2 := by
  unfold matrixIdentityEqToP
  rw [← h0]
  have h00Impl := hvImpl 0
  have e : (∏ i, v i) ^ 2 * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem maxNonnegativeIdentity_13 (hS : EquivPermCondition_2) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) (fr : BoundMaxOfFnData w δ q) {v : Fin 4 → F} (hvImpl : SubMatrixRelEqCases D v) (τ : Perm (Fin 4))
    (hz : pairedWronskianRatio D w (v ∘ τ) < maxWronskianRatio D w v) : dEqAdd D w δ v = maxNonnegative_2 D w δ (v ∘ τ) := by
  rw [← (hS K F D v hvImpl w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (equivSumComp_12 hvImpl τ) w δ q h2 ap fr).2.2 (by rwa [unfoldLeAntisymmEq_17])

theorem maxNonnegativeIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ CondSuccCondition D w t) (h0 : w (t 0) = maxCoordinateValuation w t) :
    maxNonnegative D w δ t = matrixIdentityEqToP D w δ t := by
  unfold maxNonnegative; rw [if_neg hn, if_pos h0]

theorem powIdentity_950 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (h01Impl : w (t 0 + t 1) = maxCoordinateValuation w t) (hscImpl : smallerPairValuationRatio w t = 1) (hA : maxCoordinateValuation w t ≠ 0) :
    ((w (t 0 + t 1) / maxCoordinateValuation w t) ^ 7 * e ^ 2 / smallerPairValuationRatio w t ^ 5) ^ 7 = e ^ 14 := by
  rw [h01Impl, div_self hA, hscImpl]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem maxNonnegativeDistinct {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    maxNonnegative D w δ t ^ 14 ≤ maxNonnegative_2 D w δ t ∧ (w (t 0 + t 1) = maxCoordinateValuation w t → smallerPairValuationRatio w t = 1 → maxCoordinateValuation w t ≠ 0 →
      maxWronskianRatio D w t ^ 14 ≤ maxNonnegative_2 D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun h01Impl hscImpl hA => ?_⟩
  unfold maxNonnegative_2
  rw [powIdentity_950 w t _ h01Impl hscImpl hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem powBoundInProof_1898 {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem powBoundInProof_1080 {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem subringIdentityBound_3 (hS : EquivPermCondition_2) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : IsHomogeneousSubalgebraCondition 2 w δ) (fr : BoundMaxOfFnData w δ q) {v : Fin 4 → F} (hvImpl : SubMatrixRelEqCases D v) (ofMulPow_2 : (2 : F) ≠ 0)
    (h0 : w (v 0) = maxCoordinateValuation w v) (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (hallImpl : ∀ i, ¬ CondSuccCondition D w (toFunInvFun i v)) :
    w ((∏ i, v i) ^ 2 * subringIdentity D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ dEqAdd D w δ v ∧
    w ((∏ i, v i) ^ 2 * subringIdentity D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ dEqAdd D w δ v ∧
    w ((∏ i, v i) ^ 2 * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ dEqAdd D w δ v := by
  have hNeInProof := hvImpl.ne
  have hPowEqZeroLe : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have hPowEqLeRfl_2 := subringIdentityEqPow_4 D w hNeInProof h0 1 3 2 (by rw [hPowEqZeroLe]; ring)
  have hPowEqPowLePowRight_75 := subringIdentityEqPow_4 D w hNeInProof h0 2 3 1 (by rw [hPowEqZeroLe]; ring)
  have hPowEqPowLePowRight_58 := subringIdentityEqPow_4 D w hNeInProof h0 2 1 3 (by rw [hPowEqZeroLe]; ring)
  have hGj := prodEqPow_16 D w δ hNeInProof h0
  have hA0Impl : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (hNeInProof 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hA0Impl), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← h01Impl, div_self hA0Impl]
  have hpp : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hPowEqPowLePowRight_51 : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ maxWronskianRatio D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ maxWronskianRatio D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have hPowEqPowLePowRight_67 : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ maxWronskianRatio D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have hPowEqAddMem_6 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ maxWronskianRatio D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ maxWronskianRatio D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have hPowIdentity_531 : ∀ t : Fin 4 → F, (matrixIdentityEqToP D w δ t ^ 2) ^ 7 = matrixIdentityEqToP D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have hValuationIdentity_24 : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (hNeInProof 3) (hNeInProof 0))
  rw [hPowEqLeRfl_2, hPowEqPowLePowRight_75]
  by_cases hz : NonnegativeMaxNonnegativeCondition D w v
  swap
  · have hR : dEqAdd D w δ v =
        max (maxWronskianRatio D w v) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold dEqAdd; rw [dif_neg hz]
    rw [hR, hGj, hPowIdentity_531]
    have hjk : matrixIdentityEqToP D w δ v ≤ Finset.univ.sup fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨powBoundInProof_1898 (hPowEqPowLePowRight_51.trans ?_), powBoundInProof_1898 (hPowEqPowLePowRight_67.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : toFunInvFun 0 v = v := by funext j; simp [toFunInvFun]
    change pairedWronskianRatio D w (toFunInvFun 0 v) < maxWronskianRatio D w v at hi
    rw [ht] at hi
    have hn0Impl := hallImpl 0
    rw [ht] at hn0Impl
    rw [(hS K F D v hvImpl w δ q h2 ap fr).2.2 hi, hGj, hPowIdentity_531]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => hn0Impl ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans h01Impl.le), hlt⟩)
    have hscImpl : smallerPairValuationRatio w v = w (v 3 / v 0) := by
      unfold smallerPairValuationRatio
      rw [← h01Impl, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have hT2Impl : (w (v 3 / v 0) ^ 2 * maxWronskianRatio D w v ^ 2) ^ 7 ≤ maxNonnegative_2 D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * maxWronskianRatio D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7 := by
            rw [he, hscImpl, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ maxNonnegative_2 D w δ v := by unfold maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans hT2Impl, ?_, ?_⟩
    · rw [hValuationIdentity_24, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ maxNonnegative_2 D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (maxNonnegativeDistinct D w δ v).1
      rwa [maxNonnegativeIdentity_6 D w δ v hn0Impl h0] at h
  ·
    change pairedWronskianRatio D w (toFunInvFun 1 v) < maxWronskianRatio D w v at hi
    have hR := maxNonnegativeIdentity_13 hS D w δ q h2 ap fr hvImpl (Equiv.swap 1 (Fin.succ 1)) hi
    change dEqAdd D w δ v = maxNonnegative_2 D w δ (toFunInvFun 1 v) at hR
    have hnt := hallImpl 1
    set t := toFunInvFun 1 v with htdef
    have t0 : t 0 = v 0 := by simp [htdef, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [htdef, toFunInvFun]
    have t2 : t 2 = v 1 := by simp [htdef, toFunInvFun]
    have t3Impl : t 3 = v 3 := by simp [htdef, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have hnA : maxCoordinateValuation w t = maxCoordinateValuation w v := unfoldLeAntisymmEq_6 w v _
    have hSwapApplyDef_21 : maxWronskianRatio D w t = maxWronskianRatio D w v := unfoldLeAntisymmEq_17 D w v _
    have hitImpl : pairedWronskianRatio D w t < maxWronskianRatio D w t := by rw [hSwapApplyDef_21]; exact hi
    have he : w (t 0 + t 1) = maxCoordinateValuation w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨hitImpl, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, t3Impl, ← h23, heq]; exact hc
    have hscImpl : smallerPairValuationRatio w t = 1 := by
      unfold smallerPairValuationRatio
      rw [t0, t1, t2, t3Impl, hnA, ← h0, ← h01Impl, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self hA0Impl]
    have hT := (maxNonnegativeDistinct D w δ t).2 he hscImpl (by rw [hnA, ← h0]; exact hA0Impl)
    rw [hSwapApplyDef_21] at hT
    have hptImpl : (∏ i, t i) = ∏ i, v i := by
      simp only [htdef, toFunInvFun, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : matrixIdentityEqToP D w δ t = matrixIdentityEqToP D w δ v := by
      unfold matrixIdentityEqToP
      rw [hnA, hptImpl, t1, t2, t3Impl, unfoldSymbolEq_8 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (maxNonnegativeDistinct D w δ t).1
    rw [maxNonnegativeIdentity_6 D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, hGj, hPowIdentity_531]
    exact ⟨(powBoundInProof_1898 hPowEqPowLePowRight_51).trans hT, (powBoundInProof_1898 hPowEqPowLePowRight_67).trans hT, hjs⟩
  ·
    change pairedWronskianRatio D w (toFunInvFun 2 v) < maxWronskianRatio D w v at hi
    have hR := maxNonnegativeIdentity_13 hS D w δ q h2 ap fr hvImpl (Equiv.swap 1 (Fin.succ 2)) hi
    change dEqAdd D w δ v = maxNonnegative_2 D w δ (toFunInvFun 2 v) at hR
    have hnt := hallImpl 2
    set t := toFunInvFun 2 v with htdef
    have t0 : t 0 = v 0 := by simp [htdef, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [htdef, toFunInvFun]
    have t2 : t 2 = v 2 := by simp [htdef, toFunInvFun, Equiv.swap_apply_of_ne_of_ne]
    have t3Impl : t 3 = v 1 := by simp [htdef, toFunInvFun]
    have hnA : maxCoordinateValuation w t = maxCoordinateValuation w v := unfoldLeAntisymmEq_6 w v _
    have hSwapApplyDef_21 : maxWronskianRatio D w t = maxWronskianRatio D w v := unfoldLeAntisymmEq_17 D w v _
    have hitImpl : pairedWronskianRatio D w t < maxWronskianRatio D w t := by rw [hSwapApplyDef_21]; exact hi
    have he : w (t 0 + t 1) = maxCoordinateValuation w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨hitImpl, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, t3Impl, ← h01Impl]; exact hc
    have hscImpl : smallerPairValuationRatio w t = 1 := by
      unfold smallerPairValuationRatio
      rw [t0, t1, t2, t3Impl, hnA, ← h0, ← h01Impl, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self hA0Impl]
    have hT := (maxNonnegativeDistinct D w δ t).2 he hscImpl (by rw [hnA, ← h0]; exact hA0Impl)
    rw [hSwapApplyDef_21] at hT
    have hptImpl : (∏ i, t i) = ∏ i, v i := by
      simp only [htdef, toFunInvFun, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (maxNonnegativeDistinct D w δ t).1
    rw [maxNonnegativeIdentity_6 D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have evalRingHomInProof_6 := prodEqPow_16 D w δ (v := t)
      (fun i => by simp only [htdef, toFunInvFun, Function.comp]; exact hNeInProof _)
      (by rw [t0, hnA, h0])
    rw [hptImpl, t0, t1, t2, t3Impl] at evalRingHomInProof_6
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
    have hinv := addLeMax_42 D ap ofMulPow_2 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := hNeInProof 3; field_simp
    rw [e1, e2] at hinv
    have hjle : w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (jjImpl D δ (v 3 / v 1) (v 2 / v 1))) (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v
            1)))) := by
      have e : jjImpl D δ (v 1 / v 3) (v 2 / v 3) =
          (jjImpl D δ (v 3 / v 1) (v 2 / v 1) + jjImpl D δ (v 1 / v 3) (v 2 / v 3)) - jjImpl D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(powBoundInProof_1898 hPowEqPowLePowRight_51).trans hT, (powBoundInProof_1898 hPowEqPowLePowRight_67).trans hT, ?_⟩
    rcases le_max_iff.mp hjle with h | h
    · refine (pow_le_pow_left' (powBoundInProof_1080 w _ _ h) 7).trans ?_
      rw [evalRingHomInProof_6, hPowIdentity_531]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (powBoundInProof_1080 w _ _ h) 7).trans ?_
      rw [hPowEqLeRfl_2]; exact (powBoundInProof_1898 hPowEqPowLePowRight_51).trans hT
    · refine (pow_le_pow_left' (powBoundInProof_1080 w _ _ h) 7).trans ?_
      rw [hPowEqPowLePowRight_58]; exact (powBoundInProof_1898 hPowEqAddMem_6).trans hT

theorem powBoundInProof_1731 {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem gamLePow_2 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : CondSuccCondition D (S.w d) (u ∘ σ)) (h1Impl : ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ σ)) (hallImpl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ))))
    (h0Impl : S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hvImpl := equivSumComp_12 hu σ
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have valuationAlgebraMap_5 := addIdentity_1013 S d hvImpl h1
  have polynomialPadicAlgCl_2 := gamLeSize hA D u hu S q0 q hB hq0Impl hq d (u ∘ σ) hvImpl h1 ofMulPow_2
  have hbdImpl := subringIdentityBound_3 hS D S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl hvImpl ofMulPow_2 h0Impl valuationAlgebraMap_5.2.2 valuationAlgebraMap_5.2.1
      valuationAlgebraMap_5.1 hallImpl
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u = dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl).2.1 σ).symm
  set v := u ∘ σ with hvdef
  have hNeInProof := hvImpl.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
  have heightLeFinrank : size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, subringIdentityIdentity_74, subringIdentityIdentity_74]
    refine max_le ?_ (le_max_right _ _)
    have hj := subLeMax_14 D S.subgroupEquivIdentity ofMulPow_2 hx hy
    have e : jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.finsuppStrictBound.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [hvdef, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.finsuppStrictBound z →
      S.finsuppStrictBound ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v →
      isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 v / v 0) - (gam_3 D (S.δ d) (q d) v / v 0)) ≤
        S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
    intro z hz hG
    unfold isUnitIffEval
    rw [hpu, hu0, ← sub_div, hCardLeR]
    have hX : S.finsuppStrictBound (prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound z ^ 2 :=
      polynomialPadicAlgCl_2.trans (by gcongr)
    calc S.finsuppStrictBound ((∏ i, v i) ^ 2 * ((prodMemF D S.δ0 q0 v - gam_3 D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.finsuppStrictBound 2 ^ 7 * S.finsuppStrictBound ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (powBoundInProof_1731 S.finsuppStrictBound (hNeInProof 0) hX) 7
      _ = S.finsuppStrictBound 2 ^ 49 * S.finsuppStrictBound ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 v := by gcongr
  rcases le_max_iff.mp heightLeFinrank with h | h
  · exact hfin _ h hbdImpl.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h hbdImpl.1
  · exact hfin _ h hbdImpl.2.1

namespace equivLePow_6

def E3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + subringIdentity D (v 1 / v 3) * gam D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (subringIdentity D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1))) (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (subringIdentity D (v 1 / v 3)) * w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)) * w (subringIdentity D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) ^ 2) (w (v 3 * E3 D δ q v)))

def expIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * subringIdentity D (-v 1 / v 3) ^ 2 - natDegreeIdentity D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * natDegreeIdentity D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * subringIdentity D (-v 1 / v 3) * (subringIdentity D (-(v 0 + v 1) / v 1) - subringIdentity D (-v 1 / v 3))

def e3Impl {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  natDegreeIdentity D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - subringIdentity D (-v 1 / v 3) ^ 2

def rangeEqIdeal {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * subringIdentity D (v 1 / v 3) * (-v 1 / v 3 * subringIdentity D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * subringIdentity D (v 0 / v 1))

theorem equivSumComp_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem unfoldEquivEq_5 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : isUnitIffEval w (u ∘ σ) E = isUnitIffEval w u E := by
  unfold isUnitIffEval
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem addEqOne_23 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem mulBoundInProof_511 {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem castOfNatMulZeroLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem subringIdentityBound_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (jjImpl D δ (-g) h - jjImpl D δ g h) ≤ w (subringIdentity D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * jjImpl D δ (1 + g) h - g * jjImpl D δ g h) ≤ w (subringIdentity D h)) ∧
    (∀ g h : F, jjImpl D δ g h = -jjImpl D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := castOfNatMulZeroLe w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases hMulMemLattice_2 : (2 : F) = 0
    · simp [jjImpl, hMulMemLattice_2]
    have e : jjImpl D δ (-g) h - jjImpl D δ g h = -(δ (-g) + δ g) * subringIdentity D h / (2 * g) := by
      unfold jjImpl symbol subringIdentity
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine mulBoundInProof_511 w _ _ _ (mul_ne_zero hMulMemLattice_2 hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases hMulMemLattice_2 : (2 : F) = 0
    · simp [jjImpl, hMulMemLattice_2]
    have e : jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * subringIdentity D h / (2 * g * g') := by
      unfold jjImpl symbol subringIdentity
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine mulBoundInProof_511 w _ _ _ (mul_ne_zero (mul_ne_zero hMulMemLattice_2 hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh hMem_25
    by_cases hMulMemLattice_2 : (2 : F) = 0
    · simp [jjImpl, hMulMemLattice_2]
    have e : (1 + g) * jjImpl D δ (1 + g) h - g * jjImpl D δ g h = (δ (1 + g) - δ g) * subringIdentity D h / 2 := by
      unfold jjImpl symbol subringIdentity
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine mulBoundInProof_511 w _ _ _ hMulMemLattice_2 ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left hMem_25, mul_one] at this
    exact this
  · intro g h
    unfold jjImpl symbol
    ring

theorem aEqB_84 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b) (hPrimrecSuccEqZero_4 : primrecSucc a = 0)
    (hobImpl : primrecSucc b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl hPrimrecSuccEqZero_4 hobImpl
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem unfoldValuationEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0) (h1 : CondSuccCondition D (S.w d) v) : S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1) := by
  unfold CondSuccCondition at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra hNeInProof
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) hNeInProof] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply aEqB_84
  · exact (Valuation.ne_zero_iff _).2 (hvImpl 0)
  · exact (Valuation.ne_zero_iff _).2 (hvImpl 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.hPrimrecSuccEqZero _
  · exact S.hPrimrecSuccEqZero _

theorem subringIdentityEqSub_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = D x / x - D y / y := by
  unfold subringIdentity
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem gamEqExpIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) :
    v 3 * (E3 D δ q v - gam_3 D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      rangeEqIdeal D v + -v 0 / v 1 * (-v 1 / v 3) * expIdentity_5 D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * e3Impl D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, hNeInProof, hoff, -⟩ := hvImpl
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have h01Impl : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold E3 prodMemF gam_3 gam expIdentity_5 e2 e3Impl rangeEqIdeal
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = f3Impl
  generalize natDegreeIdentity D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = f4
  rw [subringIdentityEqSub_7 D h1 h3, subringIdentityEqSub_7 D (neg_ne_zero.2 h1) h3,
    subringIdentityEqSub_7 D h0 h1, subringIdentityEqSub_7 D h2 h3, subringIdentityEqSub_7 D h01Impl h3,
    subringIdentityEqSub_7 D (neg_ne_zero.2 h01Impl) h1]
  have hAddDistinct_8 : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem unfoldSymbolEq_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring

theorem subringIdentityIdentity_199 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  simp [subringIdentity, neg_div_neg_eq]

theorem subringIdentityIdentity_51 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : subringIdentity D (g * g') = subringIdentity D g + subringIdentity D g' := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem addLeM_6 {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem subringIdentityBound_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (U : F) (hU : U ≠ 0) : w (jjImpl D δ (-1) U) ≤ w (subringIdentity D U) := by
  have hJImpl := (subringIdentityBound_5 D w δ h2 hap).1 1 U one_ne_zero hU
  have e : jjImpl D δ 1 U = δ 1 / 2 * subringIdentity D U := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (jjImpl D δ 1 U) ≤ w (subringIdentity D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (subringIdentity D U) ≤ 1 * w (subringIdentity D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (subringIdentity D U) := one_mul _
  calc w (jjImpl D δ (-1) U) = w ((jjImpl D δ (-1) U - jjImpl D δ 1 U) + jjImpl D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (subringIdentity D U) := max_le hJImpl h3

theorem expIdentityLeMul_2 (hL : ModelCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hAddNeZero_2 : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * expIdentity_5 D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v hvImpl w δ q h2 hap hq
  have hJImpl := subringIdentityBound_5 D w δ h2 hap
  have h0 := hvImpl.ne 0
  have h1 := hvImpl.ne 1
  have h3 := hvImpl.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : subringIdentity D (-v 1 / v 3) = subringIdentity D (v 1 / v 3) := by
    rw [neg_div, subringIdentityIdentity_199]
  have hCNotMemAdjoin : subringIdentity D (-v 0 / v 1) = subringIdentity D (v 0 / v 1) := by
    rw [neg_div, subringIdentityIdentity_199]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := ⟨_, rfl⟩
  have extInProof_24 : w (subringIdentity D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have phiInProof_4 : w (subringIdentity D (-v 0 / v 1)) ≤ M := by
    rw [hCNotMemAdjoin, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have hJLeM : w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have hByIdentity_413 : w (jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := hJImpl.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := hJImpl.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (jjImpl D δ (-v 0 / v 1) (v 1 / v 3) - jjImpl D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (jjImpl D δ (-v 1 / v 3) (-v 0 / v 1) - jjImpl D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans phiInProof_4
    rw [hJImpl.2.2.2, Valuation.map_neg]
    calc w (jjImpl D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((jjImpl D δ (-v 1 / v 3) (-v 0 / v 1) - jjImpl D δ (v 1 / v 3) (-v 0 / v 1)) +
            jjImpl D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [hJImpl.2.2.2, Valuation.map_neg]
        calc w (jjImpl D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((jjImpl D δ (-v 0 / v 1) (v 1 / v 3) - jjImpl D δ (v 0 / v 1) (v 1 / v 3)) +
                jjImpl D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [hJImpl.2.2.2, Valuation.map_neg]
            exact hJLeM
  have hom1 : subringIdentity D (-1 : F) = 0 := by simp [subringIdentity]
  have hAddGt : jjImpl D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [jjImpl, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((subringIdentityBound_14 D w δ h2 hap _ hU).trans extInProof_24) (max_le zero_le extInProof_24)
  have hs2Impl : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le hByIdentity_413 (max_le phiInProof_4 extInProof_24)
  have hEquivIdentity : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := hJImpl.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [hAddGt, sub_zero] at t
    refine max_le ?_ (max_le ?_ extInProof_24)
    · calc w (jjImpl D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((jjImpl D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) +
              jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans extInProof_24) hByIdentity_413
    · rw [subringIdentityIdentity_51 D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le phiInProof_4 extInProof_24)
  have hSBound_4 : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hAddGt, map_zero]
    exact max_le zero_le (max_le extInProof_24 extInProof_24)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have T2Impl := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have hOneNeZeroIdentity_5 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : expIdentity_5 D δ q v =
      (natDegreeIdentity D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - natDegreeIdentity D δ q (-1) (-v 1 / v 3) -
          natDegreeIdentity D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (natDegreeIdentity D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          natDegreeIdentity D δ q (-v 0 / v 1) (-v 1 / v 3) -
          natDegreeIdentity D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (natDegreeIdentity D δ q (-1) (-v 1 / v 3) - subringIdentity D (-v 1 / v 3) ^ 2) +
        (natDegreeIdentity D δ q (-v 1 / v 3) (-v 1 / v 3) - subringIdentity D (-v 1 / v 3) ^ 2) := by
    unfold expIdentity_5
    rw [eA, eB, unfoldSymbolEq_14 D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      unfoldSymbolEq_14 D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (expIdentity_5 D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact addLeM_6 w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 hEquivIdentity)))
      (T2Impl.trans (mono _ (max_le hs2Impl hSBound_4))) (hOneNeZeroIdentity_5.1.trans (mono _ extInProof_24)) (hOneNeZeroIdentity_5.2.1.trans (mono _ extInProof_24))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, h01Impl,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (expIdentity_5 D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem subringIdentityIdentity_235 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  simp [subringIdentity, neg_div_neg_eq]

theorem maxBound_130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (jjImpl D δ (-g) (-h)) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  obtain ⟨hJs, -, -, hInrEqEval⟩ := subringIdentityBound_5 D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [subringIdentityIdentity_235] at e1
  have hsplit : jjImpl D δ (-g) (-h) = (jjImpl D δ (-g) (-h) - jjImpl D δ g (-h))
      + (-(jjImpl D δ (-h) g - jjImpl D δ h g)) + jjImpl D δ g h := by
    linear_combination hInrEqEval g (-h) - hInrEqEval g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem mulBoundInProof_383 (hL : ModelCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hAddNeZero_2 : w (v 0) < w (v 3)) :
    w (rangeEqIdeal D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have hNeInProof := hvImpl.ne
  have hv1 : v 1 ≠ 0 := hNeInProof 1
  have h1Impl : v 1 / v 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have h0Impl : v 0 / v 1 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← h01Impl]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, h01Impl, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := addEqOne_23 w v hvImpl.eq (hNeInProof 3) h23
  have hPdef : P D w δ v = max (w (subringIdentity D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold rangeEqIdeal
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * subringIdentity D (v 1 / v 3)) = w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * subringIdentity D (v 0 / v 1)) = w (subringIdentity D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * subringIdentity D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * subringIdentity D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [hPdef]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNeInProof 1)) (hNeInProof 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (hvImpl.off 0 1 (by decide))) (hNeInProof 1)
    have honeImpl : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have hValuation : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v hvImpl w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 hValuation (by rw [honeImpl, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (jjImpl D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (subringIdentity D (-v 1 / v 3))) * w (subringIdentity D (-v 1 / v 3)) := hS
    rw [honeImpl, neg_div, subringIdentityIdentity_235] at hS'
    have hJImpl := maxBound_130 D w δ h2 hap (v 1 / v 3) (v 0 / v 1) h1Impl h0Impl
    have hvalImpl : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (jjImpl D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (subringIdentity D (v 1 / v 3))) ≤
        max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) :=
      max_le (hJImpl.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (subringIdentity D (v 1 / v 3)) ≤
        max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [hvalImpl, hPdef]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem unfoldSymbolEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring

theorem subringIdentityIdentity_66 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem maxBound_201 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem maxLeX (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem subringIdentityLeMax_20 (hL : ModelCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (natDegreeIdentity D δ q U (g * U) - natDegreeIdentity D δ q U g - subringIdentity D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (subringIdentity D U)) ^ 2 := by
  obtain ⟨c1, -, c3Impl, -⟩ := hL K F D v hvImpl w δ q h2 hap hq g U U hg hU hU
  have hAddGt : size D w δ U U = w (subringIdentity D U) := by
    simp only [size, jjImpl, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [hAddGt] at c1
  have e : natDegreeIdentity D δ q U (g * U) - natDegreeIdentity D δ q U g - subringIdentity D U ^ 2 =
      (natDegreeIdentity D δ q (g * U) U - natDegreeIdentity D δ q g U - natDegreeIdentity D δ q U U) +
        (natDegreeIdentity D δ q U U - subringIdentity D U ^ 2) := by
    rw [unfoldSymbolEq_5 D δ q U (g * U), unfoldSymbolEq_5 D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (c3Impl.trans ?_))
  gcongr
  exact le_max_right _ _

theorem powLeMul_53 (hL : ModelCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hAddNeZero_2 : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * e3Impl D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := hvImpl.ne 0
  have n1 := hvImpl.ne 1
  have toNNRealSubmodule := hvImpl.ne 3
  have hP0NeP1 : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  obtain ⟨LamAlgebraicNumbersCondition, -, IdealCondition, SubmoduleIdealConditionCondition⟩ := subringIdentityBound_5 D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have submoduleSubfield_5 : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have closedBallMembership : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 hP0NeP1) n1
  have maxCoordinateValuation : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have instIsUltrametricDistMatrix : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) toNNRealSubmodule
  have hMulIdentityEqAckMonoRight : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hP1Distinct : v 1 / v 3 ≠ 0 := div_ne_zero n1 toNNRealSubmodule
  have w1Impl : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have hToOverEqSpecIdentity : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, h01Impl, div_self w1Impl]
  have submoduleInProof_166 : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, h01Impl]
  have isWeightedHomogeneousIffFilter : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [submoduleSubfield_5]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [hToOverEqSpecIdentity, map_one, max_self]
  have hSubringIdentityIdentity_48 : subringIdentity D (-v 1 / v 3) = subringIdentity D (v 1 / v 3) := by
    rw [neg_div, subringIdentityIdentity_66]
  have hSubringIdentityIdentity_56 : subringIdentity D (-v 0 / v 1) = subringIdentity D (v 0 / v 1) := by
    rw [neg_div, subringIdentityIdentity_66]
  have hMaxBound_14 : w (jjImpl D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    rw [SubmoduleIdealConditionCondition, Valuation.map_neg, neg_div, neg_div]
    have a1 := LamAlgebraicNumbersCondition (v 1 / v 3) (-(v 0 / v 1)) hP1Distinct (neg_ne_zero.2 hMulIdentityEqAckMonoRight)
    have a2 := LamAlgebraicNumbersCondition (v 0 / v 1) (v 1 / v 3) hMulIdentityEqAckMonoRight hP1Distinct
    rw [subringIdentityIdentity_66] at a1
    have b1Impl : w (jjImpl D δ (v 1 / v 3) (-(v 0 / v 1))) = w (jjImpl D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [SubmoduleIdealConditionCondition, Valuation.map_neg]
    have b2Impl : w (jjImpl D δ (v 0 / v 1) (v 1 / v 3)) = w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [SubmoduleIdealConditionCondition, Valuation.map_neg]
    refine (maxBound_201 w _ (jjImpl D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [b1Impl]
      refine (maxBound_201 w _ (jjImpl D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [b2Impl]
        exact le_max_left _ _
  have kUImpl : w (-(v 0 + v 1) / v 1) * w (subringIdentity D (-v 1 / v 3)) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    rw [hSubringIdentityIdentity_48]
    exact (mul_le_of_le_one_left' isWeightedHomogeneousIffFilter).trans (le_max_of_le_right (le_max_right _ _))
  have hMap : w (-(v 0 + v 1) / v 1) * w (subringIdentity D (-(v 0 + v 1) / v 1)) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * subringIdentity D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * subringIdentity D (-v 0 / v 1) := by
      unfold subringIdentity
      rw [mul_div_cancel₀ _ closedBallMembership, mul_div_cancel₀ _ maxCoordinateValuation, submoduleSubfield_5, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, hToOverEqSpecIdentity, one_mul, hSubringIdentityIdentity_56]
    exact le_max_of_le_right (le_max_left _ _)
  have mulEqAdd : w (-(v 0 + v 1) / v 1) * w (jjImpl D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    have t := IdealCondition (-(v 0 + v 1) / v 1) (-v 1 / v 3) closedBallMembership (by rw [hA1]; exact maxCoordinateValuation) instIsUltrametricDistMatrix isWeightedHomogeneousIffFilter
    rw [hA1, hSubringIdentityIdentity_48] at t
    rw [← map_mul]
    refine (maxBound_201 w _ (-v 0 / v 1 * jjImpl D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, hToOverEqSpecIdentity, one_mul]
      exact hMaxBound_14
  have codRestrictDual : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (subringIdentity D (-v 1 / v 3))) ≤
      max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) := by
    refine maxLeX _ _ _ _ ?_ kUImpl
    exact maxLeX _ _ _ _ mulEqAdd (maxLeX _ _ _ _ hMap kUImpl)
  have E := subringIdentityLeMax_20 hL D v hvImpl w δ q h2 hap hq _ _ closedBallMembership instIsUltrametricDistMatrix
  unfold e3Impl
  rw [hb, map_div₀, hToOverEqSpecIdentity, div_one, map_mul, map_mul, map_pow, submoduleInProof_166]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          natDegreeIdentity D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - subringIdentity D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (subringIdentity D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (subringIdentity D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (jjImpl D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem maxBound_86 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem subringIdentityIdentity_201 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  simp only [subringIdentity, map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_224 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : subringIdentity D (g * g') = subringIdentity D g + subringIdentity D g' := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem valueEqZero_974 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, jjImpl D δ g h = -jjImpl D δ h g) : jjImpl D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [jjImpl, h]
  · have e := h4 g g
    have : 2 * jjImpl D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem sizeLeMax_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (jjImpl D δ x y)) (max (w (subringIdentity D y)) (w (subringIdentity D x))) := by
  obtain ⟨LamAlgebraicNumbersCondition, NumberFieldIsCMCondition, IdealCondition, SubmoduleIdealConditionCondition⟩ := subringIdentityBound_5 D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have hh1Impl : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D y)) (w (subringIdentity D x))) with hM
  have cUImpl : w (subringIdentity D (-x)) ≤ M := by
    rw [subringIdentityIdentity_201]; exact le_max_of_le_right (le_max_right _ _)
  have isAdicCompleteIdeal_2 : w (subringIdentity D (-y)) ≤ M := by
    rw [subringIdentityIdentity_201]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (subringIdentity D (-x)) ≤ M := (mul_le_of_le_one_left' hh1Impl).trans cUImpl
  have mvPolynomialInProof_56 : w (jjImpl D δ (-y) (-x)) ≤ M := by
    have e1 : jjImpl D δ (-y) (-x) = -jjImpl D δ (-x) (-y) := SubmoduleIdealConditionCondition _ _
    have k1Impl := LamAlgebraicNumbersCondition x (-y) hx hA
    have k2Impl := LamAlgebraicNumbersCondition y x hy hx
    have e2 : jjImpl D δ x (-y) = -jjImpl D δ (-y) x := SubmoduleIdealConditionCondition _ _
    have e3Impl : jjImpl D δ y x = -jjImpl D δ x y := SubmoduleIdealConditionCondition _ _
    rw [e1, Valuation.map_neg]
    refine (maxBound_86 w _ (jjImpl D δ x (-y))).trans (max_le ?_ (k1Impl.trans isAdicCompleteIdeal_2))
    rw [e2, Valuation.map_neg]
    refine (maxBound_86 w _ (jjImpl D δ y x)).trans (max_le ?_ (k2Impl.trans ?_))
    · rw [e3Impl, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * jjImpl D δ (-y - 1) (-x)) ≤ M := by
    have k := IdealCondition (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU hh1Impl
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (maxBound_86 w _ (-y * jjImpl D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact mvPolynomialInProof_56
    · rw [Valuation.map_sub_swap]; exact k.trans cUImpl
  have hj : w (-y - 1) * w (jjImpl D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, SubmoduleIdealConditionCondition, mul_neg, Valuation.map_neg]
    have k := NumberFieldIsCMCondition (-y - 1) (-x) (-x) hy1 hU hU
    rw [valueEqZero_974 D δ (-x) SubmoduleIdealConditionCondition, sub_zero] at k
    refine (maxBound_86 w _ ((-y - 1) * jjImpl D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (subringIdentity D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, subringIdentityIdentity_224 D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * subringIdentity D (-y - 1) = -y * subringIdentity D (-y) := by
      simp only [subringIdentity, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact isAdicCompleteIdeal_2
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem gamLeMul_2 (hA : AlgImpl) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (S : DualNumberInProof 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (h01Impl : S.finsuppStrictBound (v 0) = S.finsuppStrictBound (v 1)) (h23 : S.finsuppStrictBound (v 2) = S.finsuppStrictBound (v 3)) (hAddNeZero_2 : S.finsuppStrictBound (v 0) < S.finsuppStrictBound (v 3)) :
    S.finsuppStrictBound (v 3 * (gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0)) ≤ S.finsuppStrictBound 2 * P D S.finsuppStrictBound S.δ0 v := by
  have n0 := hvImpl.ne 0
  have n1 := hvImpl.ne 1
  have toNNRealSubmodule := hvImpl.ne 3
  have hP0NeP1 : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hU0Impl : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) toNNRealSubmodule
  have hb0Impl : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hP0NeP1 toNNRealSubmodule
  have huniq := hA.2.2.2 K F D v hvImpl S q0 q hB hq0Impl hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) hU0Impl hb0Impl
  have hunit : S.finsuppStrictBound (1 + (v 0 + v 1) / v 3) = 1 := addEqOne_23 S.finsuppStrictBound v hvImpl.eq toNNRealSubmodule h23
  have e1 : v 3 * (gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [gam_3]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 toNNRealSubmodule
  have submoduleGt_4 : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have toFunFinsupp : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have evalIdentity : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← submoduleGt_4]; exact div_ne_zero (neg_ne_zero.2 hP0NeP1) n1
  have hwy : S.finsuppStrictBound (v 0 / v 1) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have heightLeFinrank := sizeLeMax_9 D S.finsuppStrictBound S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← evalIdentity, ← submoduleGt_4, ← toFunFinsupp] at heightLeFinrank
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.finsuppStrictBound (v 1 / v 0) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.finsuppStrictBound (v 1 / v 3) = S.finsuppStrictBound (v 0) / S.finsuppStrictBound (v 3) := by rw [map_div₀, h01Impl]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.finsuppStrictBound (subringIdentity D (v 0 / v 1))) (S.finsuppStrictBound (subringIdentity D (v 1 / v 3)))) with hM
  set ρ := S.finsuppStrictBound (v 0) / S.finsuppStrictBound (v 3)
  set hw := S.finsuppStrictBound (-(v 0 + v 1) / v 1)
  set sz := size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.finsuppStrictBound 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.finsuppStrictBound 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.finsuppStrictBound 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl heightLeFinrank) heightLeFinrank)
    _ = S.finsuppStrictBound 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.finsuppStrictBound 2 * P D S.finsuppStrictBound S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem subringIdentityIdentity_87 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_241 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valueEqZero_1475 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  simp [jjImpl, symbol]

theorem maxIdentity_280 (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem maxIdentity_235 (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem maxBound_205 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g0Impl g1 : F)
    (hg0 : g0Impl ≠ 0) (hg1 : g1 ≠ 0) :
    w (jjImpl D δ g1 g0Impl) ≤
      max (w (jjImpl D δ (-g1) (-(g0Impl * g1)))) (max (w (subringIdentity D g0Impl)) (w (subringIdentity D g1))) := by
  obtain ⟨hJ1, hJ2, -, extInProof_18⟩ := subringIdentityBound_5 D w δ h2 hap
  have hP : g0Impl * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have hToExtEqBy : -(g0Impl * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (subringIdentity D (-(g0Impl * g1))) ≤ max (w (subringIdentity D g0Impl)) (w (subringIdentity D g1)) := by
    rw [subringIdentityIdentity_87, subringIdentityIdentity_241 D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : jjImpl D δ g1 g0Impl = jjImpl D δ (-g1) (-(g0Impl * g1)) -
      (jjImpl D δ (-g1) (-(g0Impl * g1)) - jjImpl D δ g1 (-(g0Impl * g1))) +
      (jjImpl D δ (-(g0Impl * g1)) g1 - jjImpl D δ (g0Impl * g1) g1) +
      (jjImpl D δ (g0Impl * g1) g1 - jjImpl D δ g0Impl g1 - jjImpl D δ g1 g1) := by
    rw [extInProof_18 g1 g0Impl, extInProof_18 (-(g0Impl * g1)) g1, valueEqZero_1475]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 hToExtEqBy).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 g0Impl g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem powLeMax_52 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : BoundMaxOfFnData w δ q) (U W : F) (M : Γ)
    (extInProof_24 : w (subringIdentity D U) ≤ M) (extInProof_27 : w (subringIdentity D W) ≤ M) :
    w (jjImpl D δ U W) ^ 2 ≤ max (w (natDegreeIdentity D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : jjImpl D δ U W ^ 2 = natDegreeIdentity D δ q U W -
      (q U / U ^ 2 * subringIdentity D W ^ 2 + q W / W ^ 2 * subringIdentity D U ^ 2 + subringIdentity D U * subringIdentity D W) := by
    unfold natDegreeIdentity
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' extInProof_27 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' extInProof_24 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' extInProof_24 extInProof_27

theorem maxBound_155 (cUImpl isAdicCompleteIdeal_2 cVImpl ρ mvPolynomialInProof_56 t f X : Γ) (hMvPolynomialLeMax : mvPolynomialInProof_56 ≤ max t (max isAdicCompleteIdeal_2 cUImpl))
    (hsq : t ^ 2 ≤ max f (max isAdicCompleteIdeal_2 cUImpl ^ 2)) (hf : ρ * f ≤ max X (cUImpl * max isAdicCompleteIdeal_2 cVImpl)) :
    max (cUImpl * max (ρ * cUImpl) isAdicCompleteIdeal_2) (ρ * max mvPolynomialInProof_56 (max isAdicCompleteIdeal_2 cUImpl) ^ 2) ≤
      max (max (cUImpl * isAdicCompleteIdeal_2) (cUImpl * cVImpl)) (max (ρ * max isAdicCompleteIdeal_2 cUImpl ^ 2) X) := by
  have hM : ρ * max isAdicCompleteIdeal_2 cUImpl ^ 2 ≤ max (max (cUImpl * isAdicCompleteIdeal_2) (cUImpl * cVImpl)) (max (ρ * max isAdicCompleteIdeal_2 cUImpl ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (cUImpl * isAdicCompleteIdeal_2) (cUImpl * cVImpl)) (max (ρ * max isAdicCompleteIdeal_2 cUImpl ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [maxIdentity_280]
    exact le_max_left _ _
  apply max_le
  · rw [maxIdentity_280]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max mvPolynomialInProof_56 (max isAdicCompleteIdeal_2 cUImpl) ^ 2 ≤ max f (max isAdicCompleteIdeal_2 cUImpl ^ 2) := by
      refine (pow_le_pow_left' (max_le hMvPolynomialLeMax (le_max_right _ _)) 2).trans ?_
      rw [maxIdentity_235]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [maxIdentity_280]
    exact max_le hF hM

theorem divNeZeroFieldSimpLe {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have hNeInProof := hvImpl.ne
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2n := hNeInProof 2
  have h3 := hNeInProof 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have hWe : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have hUe : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have permInProof_12 : prodMemF D δ q (v ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [prodMemF, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [hUe, hWe]
  have hW : w (subringIdentity D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) := by
    rw [subringIdentityIdentity_87, subringIdentityIdentity_241 D _ _ hg0 hg1]
    exact w.map_add _ _
  have extInProof_24 : w (subringIdentity D (-(v 1 / v 3))) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) := by
    rw [subringIdentityIdentity_87]
    exact le_max_right _ _
  have hMvPolynomialLeMax := maxBound_205 D w δ h2 hap _ _ hg0 hg1
  have hsq := powLeMax_52 D w δ q hq _ _ _ extInProof_24 hW
  have hE : v 3 * E3 D δ q v =
      v 0 / v 3 * natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        subringIdentity D (v 1 / v 3) * gam D v * (v 3 / v 2) := by
    unfold E3
    rw [permInProof_12]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have hgam : w (gam D v) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3))) := by
    unfold gam
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * E3 D δ q v))
        (w (subringIdentity D (v 1 / v 3)) * max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * E3 D δ q v - subringIdentity D (v 1 / v 3) * gam D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right hgam _
  unfold P B
  exact maxBound_155 _ _ _ _ _ _ _ _ hMvPolynomialLeMax hsq hf

theorem powBoundInProof_1948 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (Bd : Γ) (hX : w (v 3 * X) ≤ w 2 * Bd) :
    isUnitIffEval w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * Bd ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← h01Impl, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * Bd ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * Bd) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * Bd ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold isUnitIffEval
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * Bd ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * Bd ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem leAntisymmSupLeEq_19 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hAddNeZero_2 : w (v 0) < w (v 3)) :
    maxCoordinateValuation w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← h01Impl, h23, hAddNeZero_2.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem maxLeR_6 (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem powBoundInProof_1871 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hAddNeZero_2 : w (v 0) < w (v 3)) (hz : ¬ NonnegativeMaxNonnegativeCondition D w v) (hMap_3 : isUnitIffEval w v (E3 D δ q v) ≤ dEqAdd D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ dEqAdd D w δ v := by
  have hc := leAntisymmSupLeEq_19 w v h01Impl h23 hAddNeZero_2
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ hAddNeZero_2.le zero_le
  have hLeTransIdentity_4 : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hCardLeR : maxWronskianRatio D w v ^ 14 ≤ dEqAdd D w δ v := by
    unfold dEqAdd
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ maxWronskianRatio D w v ^ 2 → X ^ 7 ≤ dEqAdd D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact hCardLeR)
  have invPosCastPosLt : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (subringIdentity D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← h01Impl]
    field_simp
  have hNonnegativeEqKey : pp D w v 1 3 = w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← h01Impl]
    field_simp
  have hNonnegativeEqLeMaxRight : pp D w v 2 3 = w (subringIdentity D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine maxLeR_6 _ _ _ _ (maxLeR_6 _ _ _ _ ?_ ?_)
    (maxLeR_6 _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [hNonnegativeEqKey, invPosCastPosLt]; field_simp
      _ ≤ maxWronskianRatio D w v * maxWronskianRatio D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = maxWronskianRatio D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [hNonnegativeEqKey, hNonnegativeEqLeMaxRight]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (hLeTransIdentity_4 2)
      _ ≤ maxWronskianRatio D w v * maxWronskianRatio D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = maxWronskianRatio D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [invPosCastPosLt]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (hLeTransIdentity_4 6)
        _ ≤ maxWronskianRatio D w v * maxWronskianRatio D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = maxWronskianRatio D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [hNonnegativeEqKey]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (hLeTransIdentity_4 8)
        _ ≤ maxWronskianRatio D w v * maxWronskianRatio D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = maxWronskianRatio D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * E3 D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * E3 D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← h01Impl, h23]
      field_simp
    rw [e]
    exact hMap_3

theorem vIdentity_48 {F : Type} (v : Fin 4 → F) : toFunInvFun 0 v = v := by
  funext j
  simp [toFunInvFun]

theorem unfoldLeAntisymmEq_27 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordinateValuation w (v ∘ σ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem arithmeticIdentity_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (v ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w v := by
  have hp : ∀ i j, Arithmetic.LevelSeven.pp D w (v ∘ σ) i j = Arithmetic.LevelSeven.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [Arithmetic.LevelSeven.pp, unfoldLeAntisymmEq_27, Function.comp_apply]
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem arithmeticEqPow_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvImpl : ∀ i, v i ≠ 0) (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    Arithmetic.LevelSeven.isUnitIffEval w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl 3)
  unfold Arithmetic.LevelSeven.isUnitIffEval
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← h01Impl, h23]
  field_simp

theorem maxLeR_2 (r x1 x2Impl powBoundInProof_2 powBoundInProof_8 R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * x2Impl ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * powBoundInProof_2 ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * powBoundInProof_8 ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 x2Impl) (max powBoundInProof_2 powBoundInProof_8) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 x2Impl) (b := max powBoundInProof_2 powBoundInProof_8)
  have e2 := hf.map_max (a := x1) (b := x2Impl)
  have e3Impl := hf.map_max (a := powBoundInProof_2) (b := powBoundInProof_8)
  rw [e1, e2, e3Impl]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem powBoundInProof_1685 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hq : BoundMaxOfFnData w δ q)
    (h01Impl : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hAddNeZero_2 : w (v 0) < w (v 3)) (hn : ¬ CondSuccCondition D w v) (hz : NonnegativeMaxNonnegativeCondition D w v) (hMap_3 : isUnitIffEval w v (E3 D δ q v) ≤ dEqAdd D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ dEqAdd D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hvImpl.ne 0)
  have hnA : maxCoordinateValuation w v = w (v 3) := by
    apply le_antisymm
    · unfold maxCoordinateValuation
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using hAddNeZero_2.le
      · simpa [← h01Impl] using hAddNeZero_2.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have hAlgebraMapMembership_2 : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have invPosCastPosLt : Arithmetic.LevelSeven.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (subringIdentity D (v 0 / v 1)) ^ 7 := by
    simp only [Arithmetic.LevelSeven.pp, map_mul, map_pow, hnA, ← h01Impl]
    field_simp
  have hNonnegativeEqKey : Arithmetic.LevelSeven.pp D w v 1 3 = w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 7 := by
    simp only [Arithmetic.LevelSeven.pp, map_mul, map_pow, hnA, ← h01Impl]
    field_simp
  have hNonnegativeEqLeMaxRight : Arithmetic.LevelSeven.pp D w v 2 3 = w (subringIdentity D (v 2 / v 3)) ^ 7 := by
    simp only [Arithmetic.LevelSeven.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have hPermIdentity : Arithmetic.LevelSeven.pp D w v 0 1 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have hAddEqValuation : Arithmetic.LevelSeven.pp D w v 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have epsInProof_12 : Arithmetic.LevelSeven.pp D w v 2 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have hP0NeP1 : Arithmetic.LevelSeven.pp D w v 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_left _ _
  have hP2Distinct : Arithmetic.LevelSeven.pp D w v 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w v := le_max_right _ _
  have ne : Arithmetic.LevelSeven.pairedWronskianRatio D w v ≤ Arithmetic.LevelSeven.maxWronskianRatio D w v := max_le hPermIdentity epsInProof_12
  have hZImpl : (Arithmetic.LevelSeven.maxWronskianRatio D w v * Arithmetic.LevelSeven.pairedWronskianRatio D w v) ^ 7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w v ^ 2) ^ 7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v := by
    unfold Arithmetic.LevelSeven.dEqAdd
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have hAevalIdentity_76 : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun i v) = Arithmetic.LevelSeven.maxWronskianRatio D w v := arithmeticIdentity_32 D w v _
    have hSwapApplyDef_13 : maxCoordinateValuation w (toFunInvFun i v) = w (v 3) := (unfoldLeAntisymmEq_27 w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hfarImpl : ((Arithmetic.LevelSeven.maxWronskianRatio D w v) ^ 2) ^ 7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ (toFunInvFun i v) →
        (Arithmetic.LevelSeven.maxWronskianRatio D w v * Arithmetic.LevelSeven.pairedWronskianRatio D w v) ^ 7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ (toFunInvFun i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * Arithmetic.LevelSeven.maxWronskianRatio D w v ^ 2) ^ 7 ≤
          Arithmetic.LevelSeven.maxNonnegative_2 D w δ (toFunInvFun i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (hAlgebraMapMembership_2 2)
    rcases hi with rfl | rfl | rfl
    · rw [vIdentity_48] at hs ⊢
      have hle0 : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← h01Impl, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm hle0 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt hle0 hAddNeZero_2⟩)
        rwa [← h01Impl]
      have hscImpl : smallerPairValuationRatio w v = w (v 0) / w (v 3) := by
        unfold smallerPairValuationRatio
        rw [hnA, ← h01Impl, h23, max_self, max_self, min_eq_left hAddNeZero_2.le]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, hscImpl]
      field_simp
    · apply hfarImpl
      have hs1 : w (toFunInvFun 1 v 0 + toFunInvFun 1 v 1) = w (v 3) := by
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ hAddNeZero_2), h23]
      have hscImpl : smallerPairValuationRatio w (toFunInvFun 1 v) = 1 := by
        unfold smallerPairValuationRatio
        rw [hSwapApplyDef_13]
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← h01Impl, h23]
        simp only [max_eq_right hAddNeZero_2.le, min_self, div_self hN]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, hSwapApplyDef_13, hscImpl, hAevalIdentity_76, div_self hN]
      simp
    · apply hfarImpl
      have hs1 : w (toFunInvFun 2 v 0 + toFunInvFun 2 v 1) = w (v 3) := by
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ hAddNeZero_2]
      have hscImpl : smallerPairValuationRatio w (toFunInvFun 2 v) = 1 := by
        unfold smallerPairValuationRatio
        rw [hSwapApplyDef_13]
        simp only [toFunInvFun, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← h01Impl, h23]
        simp only [max_eq_right hAddNeZero_2.le, max_eq_left hAddNeZero_2.le, min_self, div_self hN]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, hSwapApplyDef_13, hscImpl, hAevalIdentity_76, div_self hN]
      simp
  have hpowImpl : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v →
      x ^ 7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply maxLeR_2
  ·
    refine hpowImpl _ _ ?_ hZImpl.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (subringIdentity D (v 1 / v 3)) * w (subringIdentity D (v 0 / v 1))) ^ 7 =
        Arithmetic.LevelSeven.pp D w v 1 3 * Arithmetic.LevelSeven.pp D w v 0 1 := by
      rw [hNonnegativeEqKey, invPosCastPosLt]
      field_simp
    rw [e]
    exact mul_le_mul' hAddEqValuation hP0NeP1
  ·
    refine hpowImpl _ _ ?_ hZImpl.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (subringIdentity D (v 1 / v 3)) * w (subringIdentity D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (Arithmetic.LevelSeven.pp D w v 1 3 * Arithmetic.LevelSeven.pp D w v 2 3) := by
      rw [hNonnegativeEqKey, hNonnegativeEqLeMaxRight]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (hAlgebraMapMembership_2 2)).trans (mul_le_mul' hAddEqValuation hP2Distinct)
  ·
    rcases max_choice (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine hpowImpl _ _ ?_ hZImpl.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (subringIdentity D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (Arithmetic.LevelSeven.pp D w v 0 1 * Arithmetic.LevelSeven.pp D w v 0 1) := by
        rw [invPosCastPosLt]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (hAlgebraMapMembership_2 6)).trans (mul_le_mul' hPermIdentity hP0NeP1)
    · refine hpowImpl _ _ ?_ hZImpl.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (subringIdentity D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (Arithmetic.LevelSeven.pp D w v 1 3 * Arithmetic.LevelSeven.pp D w v 1 3)) := by
        rw [hNonnegativeEqKey]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (hAlgebraMapMembership_2 6)).trans (by gcongr)
  ·
    rw [← arithmeticEqPow_3 w v hvImpl.ne h01Impl h23]
    exact hMap_3

end equivLePow_6


theorem equivLePow_6 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : CondSuccCondition D (S.w d) (u ∘ σ)) (h1Impl : ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ σ)) (hallImpl : (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ))))
    (h0Impl : S.finsuppStrictBound ((u ∘ σ) 0) < maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h3Impl : S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) :
    isUnitIffEval S.finsuppStrictBound u (((u ∘ σ) 0 * prodMemF D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2) -
      (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hsvImpl : SubMatrixRelEqCases D (u ∘ σ) := equivLePow_6.equivSumComp_6 hu σ
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h01Impl : S.finsuppStrictBound ((u ∘ σ) 0) = S.finsuppStrictBound ((u ∘ σ) 1) := equivLePow_6.unfoldValuationEq_4 S d _ hsvImpl.ne h1
  have h23 : S.finsuppStrictBound ((u ∘ σ) 2) = S.finsuppStrictBound ((u ∘ σ) 3) := h2'.trans h3Impl.symm
  have hAddNeZero_2 : S.finsuppStrictBound ((u ∘ σ) 0) < S.finsuppStrictBound ((u ∘ σ) 3) := by rw [h3Impl]; exact h0Impl
  have hb1 := equivLePow_6.addEqOne_23 S.finsuppStrictBound (u ∘ σ) hsvImpl.eq (hsvImpl.ne 3) h23
  have hcomapImpl := equivLePow_6.gamEqExpIdentity D S.δ0 q0 (u ∘ σ) hsvImpl
  have submoduleMatrix_8 := equivLePow_6.expIdentityLeMul_2 hA.2.1 D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl h01Impl h23 hAddNeZero_2
  have hC3 := equivLePow_6.mulBoundInProof_383 hA.2.1 D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl h01Impl h23 hAddNeZero_2
  have submoduleMatrix_21 := equivLePow_6.powLeMul_53 hA.2.1 D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl h01Impl h23 hAddNeZero_2
  have depInProof_135 := equivLePow_6.gamLeMul_2 hA D (u ∘ σ) hsvImpl S q0 q hB hq0Impl hq d h01Impl h23 hAddNeZero_2
  have isAlgebraicInProof_149 := equivLePow_6.divNeZeroFieldSimpLe D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl h23
  have hc0 : S.finsuppStrictBound ((u ∘ σ) 3 * (equivLePow_6.E3 D S.δ0 q0 (u ∘ σ) - gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.finsuppStrictBound 2 * equivLePow_6.P D S.finsuppStrictBound S.δ0 (u ∘ σ) := by
    have e := congrArg S.finsuppStrictBound hcomapImpl
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ hC3.1 submoduleMatrix_8) hC3.2) submoduleMatrix_21
  have hdiff : S.finsuppStrictBound ((u ∘ σ) 3 * (equivLePow_6.E3 D S.δ0 q0 (u ∘ σ) - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.finsuppStrictBound 2 * equivLePow_6.B D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (equivLePow_6.E3 D S.δ0 q0 (u ∘ σ) - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (equivLePow_6.E3 D S.δ0 q0 (u ∘ σ) - gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 depInProof_135).trans (by gcongr)
  have hnuImpl := equivLePow_6.powBoundInProof_1948 S.finsuppStrictBound (u ∘ σ) hsvImpl.ne h01Impl h23 _ _ hdiff
  have hMap_3 : isUnitIffEval S.finsuppStrictBound (u ∘ σ) (equivLePow_6.E3 D S.δ0 q0 (u ∘ σ)) ≤ dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl).2 _ (Or.inr ⟨hallImpl, Or.inr ⟨h0Impl, h2', h3Impl, rfl⟩⟩)).1
  have hCardLeR : ((S.finsuppStrictBound ((u ∘ σ) 0) / S.finsuppStrictBound ((u ∘ σ) 3)) ^ 3 * equivLePow_6.B D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) := by
    by_cases hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound (u ∘ σ)
    · exact equivLePow_6.powBoundInProof_1685 D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl h01Impl h23 hAddNeZero_2 h1Impl hz hMap_3
    · exact equivLePow_6.powBoundInProof_1871 D (u ∘ σ) hsvImpl S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl h01Impl h23 hAddNeZero_2 hz hMap_3
  have hsym : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) = dEqAdd D S.finsuppStrictBound S.δ0 u := (hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl).2.1 σ
  show isUnitIffEval S.finsuppStrictBound u (equivLePow_6.E3 D S.δ0 q0 (u ∘ σ) - gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← equivLePow_6.unfoldEquivEq_5 S.finsuppStrictBound u σ hσ, ← hsym]
  exact hnuImpl.trans (by gcongr)

theorem valuationMapAddOfDistinctValEq_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra hNeInProof
  rw [Valuation.map_add_of_distinct_val w hNeInProof] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem arithmeticEqPow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    Arithmetic.LevelSeven.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : maxCoordinateValuation w x = a := by
    unfold maxCoordinateValuation
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * subringIdentity D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold subringIdentity
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold Arithmetic.LevelSeven.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem sumUnivFourLinearCombination {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hNeInProof : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : CondSuccCondition D w v) (h' : CondSuccCondition D w (toFunInvFun i v)) : False := by
  have hSBound_4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hPermIdentity : w (v 0) = w (v 1) := valuationMapAddOfDistinctValEq_2 w h.2.1
  have epsInProof_12 : w (v 2) = w (v 3) := by
    apply valuationMapAddOfDistinctValEq_2 w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hSBound_4
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hSBound_4, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * hSBound_4
  have triImpl : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have submoduleMatrixClosedConditionSubset : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have pairIdentity : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      Arithmetic.LevelSeven.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact arithmeticEqPow_2 D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → Arithmetic.LevelSeven.maxWronskianRatio D w x ≤ M :=
    fun x hx M hb => by
      unfold Arithmetic.LevelSeven.maxWronskianRatio
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, pairIdentity]; exact zero_le
  have subIsSymm : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (submoduleMatrixClosedConditionSubset (triImpl k₁ k₂ k₃ l e)).trans (by rw [submoduleMatrixClosedConditionSubset.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := valuationMapAddOfDistinctValEq_2 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact hPermIdentity.symm
      · exact t.symm
      · exact epsInProof_12.symm.trans t.symm
    have hx1 : ∀ k, w (toFunInvFun 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have hLe_60 : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (subIsSymm M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact hLe_60 | exact b₆
        | exact subIsSymm M _ _ b₁ | exact subIsSymm M _ _ b₂ | exact subIsSymm M _ _ b₃ | exact subIsSymm M _ _ b₄
        | exact subIsSymm M _ _ hLe_60 | exact subIsSymm M _ _ b₆
    have hn : Arithmetic.LevelSeven.pairedWronskianRatio D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : Arithmetic.LevelSeven.maxWronskianRatio D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have heImpl : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : Arithmetic.LevelSeven.pairedWronskianRatio D w v < Arithmetic.LevelSeven.maxWronskianRatio D w v := h.1
    have c2 : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 1 v) < Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le heImpl))
  · have t : w (v 0) = w (v 3) := valuationMapAddOfDistinctValEq_2 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact hPermIdentity.symm
      · exact epsInProof_12.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (toFunInvFun 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have hLe_60 : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (subIsSymm M 2 1 b₄) (subIsSymm M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact hLe_60 | exact b₆
        | exact subIsSymm M _ _ b₁ | exact subIsSymm M _ _ b₂ | exact subIsSymm M _ _ b₃ | exact subIsSymm M _ _ b₄
        | exact subIsSymm M _ _ hLe_60 | exact subIsSymm M _ _ b₆
    have hn : Arithmetic.LevelSeven.pairedWronskianRatio D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : Arithmetic.LevelSeven.maxWronskianRatio D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have heImpl : Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : Arithmetic.LevelSeven.pairedWronskianRatio D w v < Arithmetic.LevelSeven.maxWronskianRatio D w v := h.1
    have c2 : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun 2 v) < Arithmetic.LevelSeven.maxWronskianRatio D w (toFunInvFun 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le heImpl))

theorem eIdentity_36 (hA : AlgImpl) (hS : EquivPermCondition_2) (hN : HeightOneSpectrumValuationCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, FieldCharZeroCharZeroQuotData S t) (hq0Impl : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq : ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : CondSuccCondition D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      isUnitIffEval S.finsuppStrictBound u (E'' - (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  exfalso
  have hNeInProof : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have dirInProof_13 : ∃ i, CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)) := by
    by_contra hallImpl
    push_neg at hallImpl
    apply hno
    have hle : S.finsuppStrictBound ((u ∘ σ) 0) ≤ maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨hallImpl, Or.inl ⟨heq, rfl⟩⟩⟩
    · have hSBound_4 : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have hPermIdentity : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := valuationMapAddOfDistinctValEq_2 (S.w d) h1.2.1
      have epsInProof_12 : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply valuationMapAddOfDistinctValEq_2 (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination hSBound_4
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : maxCoordinateValuation (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = maxCoordinateValuation (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (hPermIdentity.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, epsInProof_12.symm.trans hj'.symm⟩
        · exact Or.inr ⟨epsInProof_12.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, t3Impl⟩
      · exact absurd (leAntisymmLeSupEq_4 S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨hallImpl, Or.inr ⟨hlt, leAntisymmLeSupEq_4 S d _ 2 t2,
          leAntisymmLeSupEq_4 S d _ 3 t3Impl, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := dirInProof_13
  by_cases hi0Impl : i = 0
  · subst hi0Impl
    apply hno
    have e : toFunInvFun 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [toFunInvFun]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact sumUnivFourLinearCombination D (S.w d) (u ∘ σ) hNeInProof hsum i hi0Impl h1 (monotoneMonotoneMap S d _ hi)

end SymbolDirectionBound

theorem hESmall : AlgPlaceMaxCondition_3 := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB hq0Impl hq d σ E E' hσ hE hEImpl
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have inlInr := hN K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hq0Impl
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ') E'' ∧
      isUnitIffEval S.finsuppStrictBound u (E'' - E') ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u by
    obtain ⟨σ', hσ', E'', hE'', hc⟩ := key
    have h1 := (inlInr.2 E hE).2 σ' E'' hσ' hE''
    calc isUnitIffEval S.finsuppStrictBound u (E - E') = isUnitIffEval S.finsuppStrictBound u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (isUnitIffEval S.finsuppStrictBound u (E - E'')) (isUnitIffEval S.finsuppStrictBound u (E'' - E')) := SymbolDirectionBound.addLeMax_52 _ _ _ _
      _ ≤ _ := max_le h1 hc
  have hAlgebraMapEqBy_5 : (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ))) → ∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)) :=
    fun h i hn => h i (SymbolDirectionBound.monotoneMonotoneMap S d _ hn)
  have hle : S.finsuppStrictBound ((u ∘ σ) 0) ≤ maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases hEImpl with ⟨hn, rfl⟩ | ⟨hallImpl, ⟨h0, rfl⟩ | ⟨hlt, h2t, hDivEqMulInvIdentity, rfl⟩⟩
  ·
    by_cases hn0Impl : CondSuccCondition D S.finsuppStrictBound (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨hn0Impl, rfl⟩,
        SymbolDirectionBound.gamLePow hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hn hn0Impl⟩
    by_cases hc : ∃ E'', GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', hE''⟩ := hc
      rcases hE'' with ⟨h, _⟩ | ⟨hOfMulPow, ⟨h0, rfl⟩ | ⟨hlt0, memComplSingletonIff, hPowBound_74, rfl⟩⟩
      · exact absurd h hn0Impl
      · exact ⟨σ, hσ, _, Or.inr ⟨hOfMulPow, Or.inl ⟨h0, rfl⟩⟩,
          SymbolDirectionBound.gamLePow_2 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hn hn0Impl hOfMulPow h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨hOfMulPow, Or.inr ⟨hlt0, memComplSingletonIff, hPowBound_74, rfl⟩⟩,
          SymbolDirectionBound.equivLePow_6 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hn hn0Impl hOfMulPow hlt0 memComplSingletonIff hPowBound_74⟩
    · obtain ⟨τ, hτ, E'', hE'', hc'⟩ := SymbolDirectionBound.eIdentity_36 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact hE''
  ·
    have h0Impl := SymbolDirectionBound.leAntisymmLeSupEq_4 S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨hAlgebraMapEqBy_5 hallImpl, Or.inl ⟨h0Impl, rfl⟩⟩, ?_⟩
    by_cases hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
    · exact SymbolDirectionBound.subLePow_7 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hallImpl h0 (hAlgebraMapEqBy_5 hallImpl) h0Impl hz
    · exact SymbolDirectionBound.subLePow_11 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hallImpl h0 (hAlgebraMapEqBy_5 hallImpl) h0Impl hz
  ·
    have h2' := SymbolDirectionBound.leAntisymmLeSupEq_4 S d _ 2 h2t
    have h3Impl := SymbolDirectionBound.leAntisymmLeSupEq_4 S d _ 3 hDivEqMulInvIdentity
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨hAlgebraMapEqBy_5 hallImpl, Or.inr ⟨hlt', h2', h3Impl, rfl⟩⟩, ?_⟩
      by_cases hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
      · exact SymbolDirectionBound.equivLePow_4 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hallImpl hlt h2t hDivEqMulInvIdentity (hAlgebraMapEqBy_5 hallImpl) hlt' h2' h3Impl hz
      · exact SymbolDirectionBound.equivLePow_2 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hallImpl hlt h2t hDivEqMulInvIdentity (hAlgebraMapEqBy_5 hallImpl) hlt' h2' h3Impl hz
    · refine ⟨σ, hσ, _, Or.inr ⟨hAlgebraMapEqBy_5 hallImpl, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u
      · exact SymbolDirectionBound.equivLePow_5 hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hallImpl hlt h2t hDivEqMulInvIdentity (hAlgebraMapEqBy_5 hallImpl) heq' h2' h3Impl hz
      · exact SymbolDirectionBound.equivLePow hA hS hN D u hu S q0 q hB hq0Impl hq d σ hσ hallImpl hlt h2t hDivEqMulInvIdentity (hAlgebraMapEqBy_5 hallImpl) heq' h2' h3Impl hz

end Arithmetic.LevelSeven
