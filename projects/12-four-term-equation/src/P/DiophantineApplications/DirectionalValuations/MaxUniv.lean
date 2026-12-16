import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace equivSwap

theorem unfoldLeSupLe {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem existsExistsMemEqSupUniv_5 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = maxCoordinateValuation w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold maxCoordinateValuation; exact h.symm⟩

theorem leAntisymmUnfoldEq_2 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  apply le_antisymm
  · unfold maxCoordinateValuation
    exact Finset.sup_le fun i _ => unfoldLeSupLe w u (σ i)
  · conv_lhs => unfold maxCoordinateValuation
    refine Finset.sup_le fun i _ => ?_
    have := unfoldLeSupLe w (u ∘ σ) (σ.symm i)
    simpa using this

theorem valuationDistinct_16 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < maxCoordinateValuation w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = maxCoordinateValuation w u ∧ w (u b) = maxCoordinateValuation w u := by
  obtain ⟨a, ha⟩ := existsExistsMemEqSupUniv_5 w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < maxCoordinateValuation w u := by
    intro b hb
    refine lt_of_le_of_ne (unfoldLeSupLe w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun hbkImpl => ?_, ha, hb'⟩
    subst hbkImpl
    exact absurd hb' (ne_of_lt hk)
  have hNeInProof : maxCoordinateValuation w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w hNeInProof hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem bNeEquiv : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem existsEquivPerm_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ GamEquivCondition D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ CondSuccCondition D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have dirInProof_13 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = maxCoordinateValuation w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨dirInProof_13 _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [leAntisymmUnfoldEq_2, hk]
  · have hlt : w (u k) < maxCoordinateValuation w u := lt_of_le_of_ne (unfoldLeSupLe w u k) hk
    obtain ⟨a, b, hab, hak, hbkImpl, ha, hb⟩ := valuationDistinct_16 w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := bNeEquiv k a b hab hak hbkImpl
    refine ⟨σ, _, h0, Or.inr ⟨dirInProof_13 σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [leAntisymmUnfoldEq_2, h0, h2, h3, ha, hb, hlt]

theorem ofMulPow (h : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ∀ E, GamEquivCondition D w δ q u E →
    isUnitIffEval w u E ≤ dEqAdd D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * dEqAdd D w δ u) : AlgPlaceMaxCondition_2 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => existsEquivPerm_12 D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem equivSumComp {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (σ : Equiv.Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem uIdentity_48 {F : Type} (u : Fin 4 → F) : toFunInvFun 0 u = u := by
  unfold toFunInvFun
  simp

theorem unfoldArithmeticEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [leAntisymmUnfoldEq_2]
  rfl

theorem leAntisymmUnfoldEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ σ) = maxWronskianRatio D w u := by
  apply le_antisymm
  · unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    rw [unfoldArithmeticEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold Arithmetic.LevelSeven.maxWronskianRatio
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [unfoldArithmeticEq]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem uIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : CondSuccCondition D w u) : NonnegativeMaxNonnegativeCondition D w u :=
  ⟨0, by rw [uIdentity_48]; exact h.1⟩

theorem integralIdentityEq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : isUnitIffEval w u 0 = 0 := by
  simp [isUnitIffEval]

theorem equivSwapEq_3 (hS : EquivPermCondition_2) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (i : Fin 3)
    (hi : pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u) : dEqAdd D w δ u = maxNonnegative_2 D w δ (toFunInvFun i u) := by
  have hvImpl : SubMatrixRelEqCases D (toFunInvFun i u) := equivSumComp D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, permInProof_11, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (toFunInvFun i u) hvImpl w δ q h2 hap hfr
  rw [← permInProof_11 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (leAntisymmUnfoldEq_3 D w u (Equiv.swap 1 i.succ)).symm)

theorem cBound_33 (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem subringIdentityIdentity_203 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_52 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    jjImpl D δ (-x) (-y) = jjImpl D δ x y + (δ y + δ (-y)) / y / 2 * subringIdentity D x -
      (δ x + δ (-x)) / x / 2 * subringIdentity D y := by
  unfold jjImpl symbol subringIdentity
  rw [map_neg, map_neg]
  ring

theorem addLeOne_11 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine cBound_33 _ _ _ (cBound_33 _ _ _ ?_)
  rw [one_mul]
  exact he

theorem sizeBound_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) :
    w (jjImpl D δ (-x) (-y)) ≤ size D w δ x y := by
  have hJImpl : w (jjImpl D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (subringIdentity D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (subringIdentity D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [subringIdentityIdentity_52]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ hJImpl ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (addLeOne_11 w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (addLeOne_11 w δ hap x) hy
      _ = _ := one_mul _

theorem sizeBound_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hfr : BoundMaxOfFnData w δ q) (u : Fin 4 → F) :
    w (prodMemF D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have hJImpl := sizeBound_35 D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (subringIdentity D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (subringIdentity D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact cBound_33 _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold prodMemF natDegreeIdentity
  rw [neg_div, neg_div, subringIdentityIdentity_203, subringIdentityIdentity_203]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hJImpl 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem subringIdentityLePow_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : maxCoordinateValuation w u ≠ 0) :
    w (∏ m, u m) * w (subringIdentity D (u i / u j)) ^ 7 ≤ maxWronskianRatio D w u * maxCoordinateValuation w u ^ 4 := by
  have e : pp D w u i j * maxCoordinateValuation w u ^ 2 = w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ maxWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (subringIdentity D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ maxCoordinateValuation w u ^ 2 * (pp D w u i j * maxCoordinateValuation w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (unfoldLeSupLe w u k) (unfoldLeSupLe w u l)) le_rfl
    _ ≤ maxCoordinateValuation w u ^ 2 * (maxWronskianRatio D w u * maxCoordinateValuation w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = maxWronskianRatio D w u * maxCoordinateValuation w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem sizeLeMax_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : maxCoordinateValuation w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) * maxCoordinateValuation w u ^ 4 := by
  have hJImpl : w (∏ m, u m) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) * maxCoordinateValuation w u ^ 4 := by
    have e : matrixIdentityEqToP D w δ u * maxCoordinateValuation w u ^ 4 =
        w (∏ m, u m) * w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold Arithmetic.LevelSeven.matrixIdentityEqToP
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (subringIdentityLePow_5 D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)) le_rfl)
  have hy := (subringIdentityLePow_5 D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u)) le_rfl)
  unfold Arithmetic.LevelSeven.size
  rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact hJImpl
  · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem valEqMax : Val fun D u w δ q => w (u 0) = maxCoordinateValuation w u →
    isUnitIffEval w u (prodMemF D δ q u / u 0) ≤ max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : maxCoordinateValuation w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := sizeLeMax_8 D w δ u hN
  have hH := sizeBound_34 D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0) ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * prodMemF D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine cBound_33 _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (prodMemF D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) * maxCoordinateValuation w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) ^ 2 * maxCoordinateValuation w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold Arithmetic.LevelSeven.isUnitIffEval
  calc _ ≤ (max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem addLeMul_52 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem maxBound_196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have e : jjImpl D δ (-x) (-y) = jjImpl D δ x y + (-((δ (-x) + δ x) / (2 * x)) * subringIdentity D y +
      (δ (-y) + δ y) / (2 * y) * subringIdentity D x) := by
    simp only [jjImpl, symbol, subringIdentity, map_neg]
    field_simp
    ring
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero hw2Impl ((Valuation.ne_zero_iff w).2 hz)))]
    exact addLeMul_52 w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * subringIdentity D y + (δ (-y) + δ y) / (2 * y) * subringIdentity D x) ≤
      max (w (subringIdentity D x)) (w (subringIdentity D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem maxBound_59 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : BoundMaxOfFnData w δ q)
    (g h : F) (hg : g ≠ 0) (listHeightLog : h ≠ 0) :
    w (natDegreeIdentity D δ q g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (jjImpl D δ g h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) :=
    le_max_left _ _
  have subringIdentity_58 : w (subringIdentity D g) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hOLeH : w (subringIdentity D h) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' hOLeH 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h listHeightLog)).trans (pow_le_pow_left' subringIdentity_58 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' subringIdentity_58 hOLeH

theorem valuationMapMulLe {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (hZImpl : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' hZImpl

theorem powLeM_10 {F : Type} [Field F] (w : Valuation F Γ) (c T1 T2Impl : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * T2Impl ^ 7) ≤ M) : w (c * (T1 + T2Impl) ^ 7) ≤ M := by
  rcases le_total (w T1) (w T2Impl) with h | h
  · have hs : w (T1 + T2Impl) ≤ w T2Impl := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + T2Impl) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem equivIdentity_43 : Val fun D u w δ q => w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    isUnitIffEval w u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤
      max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' h3Impl
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have hPowBound_4 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have hAddNeZero_2 : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hPowBound_4), h3Impl]
    exact unfoldLeSupLe w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hPowBound_4), h3Impl]
    exact unfoldLeSupLe w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', h3Impl]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * subringIdentity D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [Valuation.map_div, Valuation.map_pow, h3Impl]
  have hep : ∀ i j, w (u i * u j * subringIdentity D (u i / u j) ^ 7 / u 3 ^ 2) ≤ maxWronskianRatio D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have hs2Impl : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have hEquivIdentity : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * jjImpl D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP
    rw [leAntisymmUnfoldEq_2, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, h3Impl]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, hs2Impl, hEquivIdentity]
    ring_nf
  have permInProof_12 : prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [prodMemF, Function.comp_apply, hs1, hs2Impl, hEquivIdentity]
  have zMod_11 : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := by
    intro x
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hH : w (prodMemF D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3)))) ^ 2 := by
    rw [permInProof_12]
    refine (maxBound_59 D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, zMod_11, zMod_11]
    exact max_le (maxBound_196 D w δ hap ofMulPow_2 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold isUnitIffEval
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have polynomialEqMvPolynomial : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [polynomialEqMvPolynomial]
  apply powLeM_10
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        prodMemF D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (maxWronskianRatio D w u) (matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine valuationMapMulLe w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' hAddNeZero_2 6) (pow_le_one' h32 14)
    · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuationMapMulLe w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' hAddNeZero_2 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuationMapMulLe w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' hAddNeZero_2 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (subringIdentity D (u 1 / u 3) * gam D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / u 2 ^ 7 * gam D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (gam D u) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      unfold gam
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        subringIdentity D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine valuationMapMulLe w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine valuationMapMulLe w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' hAddNeZero_2 h13) (pow_le_one' h32 6)

theorem gamEqSubringIdentity : submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    gam_3 D δ q u = (((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * subringIdentity D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * subringIdentity D (-u 1 / u 3) * subringIdentity D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h01Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold gam_3
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold natDegreeIdentity subringIdentity
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem mulBoundInProof_437 {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem xLeY_14 {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem powBoundInProof_1460 {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem powBoundInProof_963 {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact mulBoundInProof_437 (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem powBoundInProof_1729 {a c N b e mvPolynomialBound_5 s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (hPowBound_120 : a * c * mvPolynomialBound_5 ^ 7 ≤ e * N ^ 2)
    (hZImpl : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * mvPolynomialBound_5 ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * mvPolynomialBound_5 ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' hPowBound_120 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [hZImpl]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have hPowEqPowLeOfLeOne_2 := powBoundInProof_963 hba hbc 1 (by norm_num)
    calc (a * c * mvPolynomialBound_5 ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' hPowBound_120 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [hZImpl]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hPowEqPowLeOfLeOne_2 _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem powBoundInProof_1477 {a c N b e mvPolynomialBound_5 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (hPowBound_120 : a * c * mvPolynomialBound_5 ^ 7 ≤ e * N ^ 2)
    (hZImpl : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hMLeZ : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * mvPolynomialBound_5 ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply xLeY_14 (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * mvPolynomialBound_5 ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * mvPolynomialBound_5 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := powBoundInProof_1729 hN hs hba hbc hPowBound_120 hZImpl
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left hMLeZ _) _

theorem powBoundInProof_1228 {a c N b e n hAddNeOff mvPolynomialBound_5 hSubringIdentityEqBy s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (hNeInProof : n ≤ e)
    (hPowBound_118 : a ^ 2 * hAddNeOff ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * hSubringIdentityEqBy ^ 7 ≤ n * N ^ 2)
    (hPowBound_120 : a * c * mvPolynomialBound_5 ^ 7 ≤ e * N ^ 2) (countInProof : c * hSubringIdentityEqBy ≤ max (b * mvPolynomialBound_5) (a * hAddNeOff))
    (hZImpl : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (hMLeZ : Z ≤ M)
    (ht : t ≤ hSubringIdentityEqBy ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine powBoundInProof_1460 ht ?_
  have hT := powBoundInProof_1729 hN hs hba hbc hPowBound_120 hZImpl
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (hSubringIdentityEqBy ^ 2) ^ 7 = (c ^ 2 * hSubringIdentityEqBy ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left hNeInProof _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 countInProof with h | h
    · apply xLeY_14 (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (hSubringIdentityEqBy ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * hSubringIdentityEqBy) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * mvPolynomialBound_5) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * mvPolynomialBound_5 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left hMLeZ _) _
    · apply xLeY_14 (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (hSubringIdentityEqBy ^ 2) ^ 7 * c ^ 10 = (c * hSubringIdentityEqBy) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * hAddNeOff) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * hAddNeOff ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' hPowBound_118 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (mulBoundInProof_437 hNeInProof (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem powBoundInProof_1364 {a c N b e n mvPolynomialBound_5 hSubringIdentityEqBy M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * hSubringIdentityEqBy ^ 7 ≤ n * N ^ 2) (hPowBound_120 : a * c * mvPolynomialBound_5 ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * mvPolynomialBound_5 * hSubringIdentityEqBy) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply xLeY_14 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * mvPolynomialBound_5 ^ 7 * (c ^ 2 * hSubringIdentityEqBy ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * mvPolynomialBound_5 * hSubringIdentityEqBy) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * mvPolynomialBound_5 ^ 7 * (c ^ 2 * hSubringIdentityEqBy ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have hPowEqPowLeOfLeOne_2 := powBoundInProof_963 hba hbc 1 (by norm_num)
    calc a * c * mvPolynomialBound_5 ^ 7 * (c ^ 2 * hSubringIdentityEqBy ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          mulBoundInProof_437 (mulBoundInProof_437 hPowBound_120 H23) (mul_le_mul_left hPowEqPowLeOfLeOne_2 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have hPowEqPowLeOfLeOne_2 := powBoundInProof_963 hba hbc 5 (by norm_num)
    calc a * c * mvPolynomialBound_5 ^ 7 * (c ^ 2 * hSubringIdentityEqBy ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          mulBoundInProof_437 (mulBoundInProof_437 hPowBound_120 H23) (mul_le_mul_left hPowEqPowLeOfLeOne_2 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem powBoundInProof_1840 {a c N b e n hAddNeOff mvPolynomialBound_5 hSubringIdentityEqBy s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hPowBound_118 : a ^ 2 * hAddNeOff ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * hSubringIdentityEqBy ^ 7 ≤ n * N ^ 2) (hPowBound_120 : a * c * mvPolynomialBound_5 ^ 7 ≤ e * N ^ 2)
    (SubDegCondition : a * hAddNeOff ≤ max (b * mvPolynomialBound_5) (c * hSubringIdentityEqBy)) (hZImpl : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (hMLeZ : Z ≤ M) (ht : c * t ≤ a * mvPolynomialBound_5 * hAddNeOff) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 SubDegCondition with h | h
    · apply xLeY_14 (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * mvPolynomialBound_5 * hAddNeOff) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * hAddNeOff) ^ 7 * (mvPolynomialBound_5 ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * mvPolynomialBound_5) ^ 7 * (mvPolynomialBound_5 ^ 7 * a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * mvPolynomialBound_5 ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' hPowBound_120 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [hZImpl]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left hMLeZ _) _
    · apply xLeY_14 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * mvPolynomialBound_5 * hAddNeOff) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * hAddNeOff) ^ 7 * (mvPolynomialBound_5 ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * hSubringIdentityEqBy) ^ 7 * (mvPolynomialBound_5 ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * mvPolynomialBound_5 ^ 7 * (c ^ 2 * hSubringIdentityEqBy ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          mulBoundInProof_437 (mulBoundInProof_437 hPowBound_120 H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply xLeY_14 (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * mvPolynomialBound_5 * hAddNeOff) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * mvPolynomialBound_5 ^ 7 * (a ^ 2 * hAddNeOff ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (mulBoundInProof_437 hPowBound_120 hPowBound_118) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem powBoundInProof_1914 {a c N b e n hAddNeOff mvPolynomialBound_5 hSubringIdentityEqBy s Z M t j maxNonnegative : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (hNeInProof : n ≤ e)
    (hPowBound_118 : a ^ 2 * hAddNeOff ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * hSubringIdentityEqBy ^ 7 ≤ n * N ^ 2)
    (hPowBound_120 : a * c * mvPolynomialBound_5 ^ 7 ≤ e * N ^ 2) (countInProof : c * hSubringIdentityEqBy ≤ max (b * mvPolynomialBound_5) (a * hAddNeOff))
    (hZImpl : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : maxNonnegative = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (hMLeZ : Z ≤ M) (hMaxNonnegativeLeM : maxNonnegative ^ 2 ≤ M)
    (ht : t ≤ max (j * a) hSubringIdentityEqBy ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) hSubringIdentityEqBy with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = maxNonnegative ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left hMaxNonnegativeLeM _
  · exact powBoundInProof_1228 ha hc hN hs hba hbc hNeInProof hPowBound_118 H23 hPowBound_120 countInProof hZImpl hM1 hMLeZ ht

theorem powLeM_2 {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem powBoundInProof_1786 {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact powBoundInProof_1460 ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact powBoundInProof_1460 ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem subringIdentityEqSub_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g / h) = D g / g - D h / h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_185 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_231 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * subringIdentity D g := by
  unfold subringIdentity
  rw [mul_div_cancel₀ _ hg]

theorem addIdentity_820 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    jjImpl D δ (-x) b = jjImpl D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold jjImpl symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem valGtSubringIdentity : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => CondSuccCondition D w u →
    isUnitIffEval w u ((((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * subringIdentity D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * subringIdentity D (-u 1 / u 3) * subringIdentity D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr argumentInProof_6
  obtain ⟨-, hb1, coeffInProof_53⟩ := id argumentInProof_6
  have hNeInProof := hu.ne
  have hSBound_4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have hw2Impl : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hSBound_4
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  have hNoetherian : maxCoordinateValuation w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := existsExistsMemEqSupUniv_5 w u
      rw [← hi]
      fin_cases i <;> simp [hw1, hw2Impl]
    · exact max_le (unfoldLeSupLe w u 0) (unfoldLeSupLe w u 3)
  have inlInr : maxCoordinateValuation w u ≠ 0 := by
    rw [hNoetherian]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * subringIdentity D (u i / u j) ^ 7) = Arithmetic.LevelSeven.pp D w u i j * maxCoordinateValuation w u ^ 2 :=
    fun i j => by
      unfold Arithmetic.LevelSeven.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ inlInr)).symm
  have hep : ∀ i j, Arithmetic.LevelSeven.pp D w u i j ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hArithmeticEqBy_4 : Arithmetic.LevelSeven.pairedWronskianRatio D w u ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    exact max_le (hep 0 1) (hep 2 3)
  have hPowBound_118 : w (u 0) ^ 2 * w (subringIdentity D (u 0 / u 1)) ^ 7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u * maxCoordinateValuation w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (subringIdentity D (u 2 / u 3)) ^ 7 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u * maxCoordinateValuation w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, hw2Impl] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_right _ _) _
  have hPowBound_120 : w (u 0) * w (u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u * maxCoordinateValuation w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have hscImpl : smallerPairValuationRatio w u * maxCoordinateValuation w u = min (w (u 0)) (w (u 3)) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hw1, hw2Impl, max_self, max_self]
    exact div_mul_cancel₀ _ inlInr
  have hScNeZero : smallerPairValuationRatio w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hscImpl
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at hscImpl
    · exact ha0 hscImpl.symm
    · exact hc0 hscImpl.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hSBound_4, map_zero]
  have hidImpl : (u 0 + u 1) * subringIdentity D (u 1 / u 3) + u 0 * subringIdentity D (u 0 / u 1) +
      u 2 * subringIdentity D (u 2 / u 3) = 0 := by
    have h0 := hNeInProof 0
    have h1 := hNeInProof 1
    have h2' := hNeInProof 2
    have h3 := hNeInProof 3
    rw [subringIdentityEqSub_2 D h1 h3, subringIdentityEqSub_2 D h0 h1, subringIdentityEqSub_2 D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination hSBound_4]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have SubDegCondition : w (u 0) * w (subringIdentity D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (subringIdentity D (u 1 / u 3))) (w (u 3) * w (subringIdentity D (u 2 / u 3))) := by
    have e : u 0 * subringIdentity D (u 0 / u 1) =
        -((u 0 + u 1) * subringIdentity D (u 1 / u 3) + u 2 * subringIdentity D (u 2 / u 3)) := by linear_combination hidImpl
    rw [← hw2Impl, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have countInProof : w (u 3) * w (subringIdentity D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (subringIdentity D (u 1 / u 3))) (w (u 0) * w (subringIdentity D (u 0 / u 1))) := by
    have e : u 2 * subringIdentity D (u 2 / u 3) =
        -((u 0 + u 1) * subringIdentity D (u 1 / u 3) + u 0 * subringIdentity D (u 0 / u 1)) := by linear_combination hidImpl
    rw [← hw2Impl, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : Arithmetic.LevelSeven.maxNonnegative D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (nonnegativeMaxNonnegative D δ u) ^ 7 * maxCoordinateValuation w u ^ 3 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    simp only [argumentInProof_6, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, hw2Impl]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have hZImpl : (w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5 * smallerPairValuationRatio w u ^ 5 *
      maxCoordinateValuation w u ^ 7 = w (u 0 + u 1) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 hScNeZero), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 inlInr)]
  have hValueNonneg : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hDivNeZeroDistinct_3 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (hNeInProof 3)
  have hMapDivIdentity_3 : w (u 2 / u 3) = 1 := by rw [map_div₀, hw2Impl, div_self hc0]
  have hDb : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [hNeInProof 3]
      linear_combination hSBound_4
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hAddEqSubringIdentity : w (D ((u 0 + u 1) / u 3)) = w (subringIdentity D (u 2 / u 3)) := by
    rw [hDb, Valuation.map_neg, subringIdentityIdentity_231 D (div_ne_zero (hNeInProof 2) (hNeInProof 3)), map_mul, hMapDivIdentity_3,
      one_mul]
  have hom : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, subringIdentityIdentity_185]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have hZeroLtIffIdentity_6 : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 ofMulPow_2)
  have ht1Impl : w ((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (nonnegativeMaxNonnegative D δ u) * w (u 0)) (w (subringIdentity D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = nonnegativeMaxNonnegative D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, addIdentity_820 D δ hx0 hDivNeZeroDistinct_3 ofMulPow_2, mul_sub]
      unfold nonnegativeMaxNonnegative
      congr 1
      · field_simp [hNeInProof 1, hNeInProof 3]
      · field_simp [hNeInProof 1, hNeInProof 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have hErrBound : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (subringIdentity D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ hZeroLtIffIdentity_6, mul_comm]
        exact hs
      rw [map_div₀, map_mul, hAddEqSubringIdentity, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl hErrBound)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (Arithmetic.LevelSeven.maxWronskianRatio D w u * Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5))
        (Arithmetic.LevelSeven.maxNonnegative D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact powBoundInProof_1914 ha0 hc0 hNoetherian hscImpl (le_of_lt (hw1 ▸ hb1)) (le_of_lt coeffInProof_53) hArithmeticEqBy_4 hPowBound_118 H23 hPowBound_120 countInProof
      hZImpl hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' ht1Impl 2)
  set M := max (max (Arithmetic.LevelSeven.maxWronskianRatio D w u * Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5))
        (Arithmetic.LevelSeven.maxNonnegative D w δ u ^ 2) with hM
  have hM1 : Arithmetic.LevelSeven.maxWronskianRatio D w u * Arithmetic.LevelSeven.pairedWronskianRatio D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have hMLeZ : (w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt coeffInProof_53
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have hU0Impl : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNeInProof 1)) (hNeInProof 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 hU0Impl)))]
      exact hfr.bound _
    refine powBoundInProof_1228 ha0 hc0 hNoetherian hscImpl hba hbc hArithmeticEqBy_4 hPowBound_118 H23 hPowBound_120 countInProof hZImpl hM1 hMLeZ ?_
    rw [map_mul, map_pow, hAddEqSubringIdentity]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine powBoundInProof_1477 ha0 hc0 hNoetherian hscImpl hba hbc hPowBound_120 hZImpl hMLeZ ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * subringIdentity D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine powBoundInProof_1364 ha0 hc0 hNoetherian hba hbc H23 hPowBound_120 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, hAddEqSubringIdentity, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * subringIdentity D (-u 1 / u 3) * subringIdentity D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine powBoundInProof_1840 ha0 hc0 hNoetherian hscImpl hPowBound_118 H23 hPowBound_120 SubDegCondition hZImpl hM1 hMLeZ (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    powBoundInProof_1786 w (powBoundInProof_1786 w (powBoundInProof_1786 w (powBoundInProof_1786 w h1 h2') h3) h4) h5
  have hMaxIdentity_8 : M ^ 7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    rcases max_choice (max (Arithmetic.LevelSeven.maxWronskianRatio D w u * Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5))
        (Arithmetic.LevelSeven.maxNonnegative D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (Arithmetic.LevelSeven.maxWronskianRatio D w u * Arithmetic.LevelSeven.pairedWronskianRatio D w u)
        ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * Arithmetic.LevelSeven.maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, hw2Impl, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (powLeM_2 ha0 hX) 7) hMaxIdentity_8

theorem valueEqZero_1480 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem oneMulMulOneLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem addNegCancelValuationLe_5 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, valueEqZero_1480 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (oneMulMulOneLe w δ hap)

theorem subringIdentityBound_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (hDrestrict : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (jjImpl D δ c z) ≤ w (subringIdentity D z) := by
  have e : jjImpl D δ c z = δ c / (2 * c) * subringIdentity D z := by
    unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol subringIdentity
    rw [hDrestrict]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (subringIdentity D z) ≤ 1 * w (subringIdentity D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (subringIdentity D z) := one_mul _

theorem mulLeSubringIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (jjImpl D δ (x * y) z - jjImpl D δ x z - jjImpl D δ y z) ≤ w (subringIdentity D z) := by
  have e : jjImpl D δ (x * y) z - jjImpl D δ x z - jjImpl D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * subringIdentity D z := by
    unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (subringIdentity D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (subringIdentity D z) := one_mul _

theorem unfoldArithmeticEq_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : jjImpl D δ x y = -jjImpl D δ y x := by
  unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol
  rw [mul_comm y x]
  ring

theorem valueEqZero_1356 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : jjImpl D δ x x = 0 := by
  unfold jjImpl Arithmetic.FourTermSeventhPowers.symbol
  simp

theorem subringIdentityIdentity_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_54 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem maxBound_58 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem mulLeMax_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (-1 * g) (-1 * h) - jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := addNegCancelValuationLe_5 w δ hap
  have ho : w (subringIdentity D (-1 * h)) = w (subringIdentity D h) := by rw [neg_one_mul, subringIdentityIdentity_103]
  have d1 := mulLeSubringIdentity_6 D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := subringIdentityBound_9 D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := mulLeSubringIdentity_6 D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := subringIdentityBound_9 D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := unfoldArithmeticEq_11 D δ g (-1 * h)
  have a2 := unfoldArithmeticEq_11 D δ h g
  rw [ho] at d1 c1
  have e : jjImpl D δ (-1 * g) (-1 * h) - jjImpl D δ g h =
      (jjImpl D δ (-1 * g) (-1 * h) - jjImpl D δ (-1) (-1 * h) - jjImpl D δ g (-1 * h)) +
        jjImpl D δ (-1) (-1 * h) - (jjImpl D δ (-1 * h) g - jjImpl D δ (-1) g - jjImpl D δ h g) -
        jjImpl D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem addLeMax_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (-1 * g⁻¹) (h * g⁻¹) + jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hw1Impl : w (1 : F) = 1 := map_one w
  have subringIdentity_58 : subringIdentity D g⁻¹ = -subringIdentity D g := by
    have := subringIdentityIdentity_54 D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : subringIdentity D (1 : F) = 0 := by unfold subringIdentity; simp
    linear_combination -this + h0
  have hSubringIdentityIdentity_55 : w (subringIdentity D g⁻¹) = w (subringIdentity D g) := by rw [subringIdentity_58, Valuation.map_neg]
  have hSubringIdentityEqBy_8 : w (subringIdentity D (h * g⁻¹)) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
    rw [subringIdentityIdentity_54 D h g⁻¹ hh hgi, subringIdentity_58, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := mulLeSubringIdentity_6 D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have B1Impl := subringIdentityBound_9 D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (addNegCancelValuationLe_5 w δ hap)
  have A2 := mulLeSubringIdentity_6 D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have BallEncardCondition := mulLeSubringIdentity_6 D w δ hap h2 g⁻¹ g h hgi hg hh
  have MatrixDetCondition := subringIdentityBound_9 D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) hw1Impl
    (oneMulMulOneLe w δ hap)
  have s1 := unfoldArithmeticEq_11 D δ g⁻¹ (h * g⁻¹)
  have s2 := unfoldArithmeticEq_11 D δ h g⁻¹
  have s3Impl := valueEqZero_1356 D δ g⁻¹
  have s4Impl : jjImpl D δ (g⁻¹ * g) h = jjImpl D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [hSubringIdentityIdentity_55] at A2
  have e : jjImpl D δ (-1 * g⁻¹) (h * g⁻¹) + jjImpl D δ g h =
      (jjImpl D δ (-1 * g⁻¹) (h * g⁻¹) - jjImpl D δ (-1) (h * g⁻¹) - jjImpl D δ g⁻¹ (h * g⁻¹)) +
        jjImpl D δ (-1) (h * g⁻¹) - (jjImpl D δ (h * g⁻¹) g⁻¹ - jjImpl D δ h g⁻¹ - jjImpl D δ g⁻¹ g⁻¹) +
        jjImpl D δ 1 h - (jjImpl D δ (g⁻¹ * g) h - jjImpl D δ g⁻¹ h - jjImpl D δ g h) := by
    linear_combination s1 - s2 - s3Impl + s4Impl
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans hSubringIdentityEqBy_8
  · exact B1Impl.trans hSubringIdentityEqBy_8
  · exact A2.trans (le_max_left _ _)
  · exact MatrixDetCondition.trans (le_max_right _ _)
  · exact BallEncardCondition.trans (le_max_right _ _)

theorem powBoundInProof_1946 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : BoundMaxOfFnData w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (jjImpl D δ g h) ≤ m) (hgm : w (subringIdentity D g) ≤ m)
    (measurableInProof_44 : w (subringIdentity D h) ≤ m) : w (natDegreeIdentity D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ measurableInProof_44)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm measurableInProof_44

theorem maxLeAdd_13 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = maxCoordinateValuation w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ unfoldLeSupLe w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem powLeMul_56 (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem powBoundInProof_1100 (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem powLeMax_71 (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem algVal : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) = maxCoordinateValuation w u →
    isUnitIffEval w u (prodMemF D δ q u / u 0) ≤ maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have hNeInProof := hu.ne
  have h00Impl : u 0 ≠ 0 := hNeInProof 0
  have h01Impl : u 1 ≠ 0 := hNeInProof 1
  have hAddNeZero_2 : u 3 ≠ 0 := hNeInProof 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNeInProof 1)) (hNeInProof 3)
  have hh2Impl : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNeInProof 2)) (hNeInProof 3)
  have hom1 : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, subringIdentityIdentity_103]
  have hom2 : subringIdentity D (-u 2 / u 3) = subringIdentity D (u 2 / u 3) := by rw [neg_div, subringIdentityIdentity_103]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * subringIdentity D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold Arithmetic.LevelSeven.pp
    rw [← h0, map_div₀, map_pow]
  have hByIdentity_228 : ∀ a b, pp D w u a b ≤ maxWronskianRatio D w u := by
    intro a b
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have hAlgebraMapEqUniv : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 h00Impl))).2 (unfoldLeSupLe w u c)
  have hX : ∀ y : F, w (prodMemF D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have hv0Impl : toFunInvFun i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hsvImpl : SubMatrixRelEqCases D (toFunInvFun i u) := equivSumComp D u hu (Equiv.swap 1 i.succ)
  have hEquivIdentity_9 : maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := leAntisymmUnfoldEq_2 w u (Equiv.swap 1 i.succ)
  have hEquivIdentity_6 : maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u := leAntisymmUnfoldEq_3 D w u (Equiv.swap 1 i.succ)
  have hProdIdentity_5 : ∏ k, toFunInvFun i u k = ∏ k, u k := by
    simp only [toFunInvFun, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : maxNonnegative D w δ (toFunInvFun i u) = matrixIdentityEqToP D w δ (toFunInvFun i u) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg (hnn i), if_pos (by rw [hv0Impl, hEquivIdentity_9, h0])]
  have hbe := maxLeAdd_13 w (toFunInvFun i u) hsvImpl.eq (by rw [hv0Impl, hEquivIdentity_9, h0])
    (fun hb => hnn i ⟨hi.trans_eq hEquivIdentity_6.symm, hb⟩)
  have hsne : smallerPairValuationRatio w (toFunInvFun i u) ≠ 0 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hsvImpl.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hsvImpl.ne 2)))
    · rw [hEquivIdentity_9, ← h0]
      exact (Valuation.ne_zero_iff w).2 h00Impl
  have hsbImpl : smallerPairValuationRatio w (toFunInvFun i u) ≤ w (toFunInvFun i u 0 + toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (toFunInvFun i u 2)) (w (toFunInvFun i u 3)) →
      w (u c / u 0) ≤ smallerPairValuationRatio w (toFunInvFun i u) := by
    intro c hc
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [map_div₀, h0, ← hEquivIdentity_9]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [hv0Impl]
    exact le_max_of_le_left ((unfoldLeSupLe w u c).trans h0.symm.le)
  have hjk : matrixIdentityEqToP D w δ (toFunInvFun i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (jjImpl D δ (toFunInvFun i u 1 / toFunInvFun i u 3) (toFunInvFun i u 2 / toFunInvFun i u 3) ^ 2 / u 0) ^ 7 / u 0) := by
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP
    rw [hProdIdentity_5, hEquivIdentity_9, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have hcaseImpl : w (jjImpl D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (jjImpl D δ (toFunInvFun i u 1 / toFunInvFun i u 3) (toFunInvFun i u 2 / toFunInvFun i u 3)))
          (max (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (subringIdentity D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (maxWronskianRatio D w u * pairedWronskianRatio D w (toFunInvFun i u))
          ((w (toFunInvFun i u 0 + toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u)) ^ 7 * maxWronskianRatio D w u ^ 2 /
            smallerPairValuationRatio w (toFunInvFun i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (subringIdentity D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (maxWronskianRatio D w u * pairedWronskianRatio D w (toFunInvFun i u))
          ((w (toFunInvFun i u 0 + toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u)) ^ 7 * maxWronskianRatio D w u ^ 2 /
            smallerPairValuationRatio w (toFunInvFun i u) ^ 5) := by
    have coefficientNormInProof := hsplit (subringIdentity D (-u 1 / u 3)) 1 3 2 (by rw [hAlgebraMapEqUniv]; ring)
    have hT2Impl := hsplit (subringIdentity D (-u 2 / u 3)) 2 3 1 (by rw [hAlgebraMapEqUniv]; ring)
    have hq1Impl : w (u 1 * u 3 * subringIdentity D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have hq2Impl : w (u 2 * u 3 * subringIdentity D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [hq1Impl] at coefficientNormInProof
    rw [hq2Impl] at hT2Impl
    rw [coefficientNormInProof, hT2Impl]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : toFunInvFun 0 u 1 = u 1 := rfl
      have c2 : toFunInvFun 0 u 2 = u 2 := rfl
      have c3Impl : toFunInvFun 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, c3Impl, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply maxBound_58
        rw [Valuation.map_sub_swap]
        exact mulLeMax_19 D w δ hap ofMulPow_2 _ _ hg hh2Impl
      · refine le_max_of_le_right (powBoundInProof_1100 _ _ _ _ _ hsne (hByIdentity_228 1 3) (hcs 2 ?_) hsbImpl)
        rw [c2, c3Impl]
        exact le_max_left _ _
      · refine le_max_of_le_left (powLeMul_56 _ _ _ _ (hByIdentity_228 2 3) ?_ (hc1 1))
        unfold Arithmetic.LevelSeven.pairedWronskianRatio
        rw [uIdentity_48]
        exact le_max_right _ _
    · have c1 : toFunInvFun 1 u 1 = u 2 := rfl
      have c2 : toFunInvFun 1 u 2 = u 1 := rfl
      have c3Impl : toFunInvFun 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, c3Impl, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          unfoldArithmeticEq_11 D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply maxBound_58
        rw [Valuation.map_sub_swap]
        exact mulLeMax_19 D w δ hap ofMulPow_2 _ _ hg hh2Impl
      · refine le_max_of_le_left (powLeMul_56 _ _ _ _ (hByIdentity_228 1 3) ?_ (hc1 2))
        unfold Arithmetic.LevelSeven.pairedWronskianRatio
        exact le_max_of_le_right (le_of_eq (unfoldArithmeticEq D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (powBoundInProof_1100 _ _ _ _ _ hsne (hByIdentity_228 2 3) (hcs 1 ?_) hsbImpl)
        rw [c2, c3Impl]
        exact le_max_left _ _
    · have c1 : toFunInvFun 2 u 1 = u 3 := rfl
      have c2 : toFunInvFun 2 u 2 = u 2 := rfl
      have c3Impl : toFunInvFun 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, c3Impl, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (jjImpl D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply maxBound_58
        rw [sub_neg_eq_add, add_comm]
        exact addLeMax_38 D w δ hap ofMulPow_2 _ _ hg hh2Impl
      · refine le_max_of_le_right (powBoundInProof_1100 _ _ _ _ _ hsne (hByIdentity_228 1 3) (hcs 2 ?_) hsbImpl)
        rw [c2, c3Impl]
        exact le_max_left _ _
      · refine le_max_of_le_right (powBoundInProof_1100 _ _ _ _ _ hsne (hByIdentity_228 2 3) (hcs 1 ?_) hsbImpl)
        rw [c2, c3Impl]
        exact le_max_right _ _
  obtain ⟨hjj, coefficientNormInProof, hT2Impl⟩ := hcaseImpl
  have hm := powBoundInProof_1946 D w δ q hfr _ _ hg hh2Impl _ hjj
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have permInProof_12 : prodMemF D δ q u = natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← permInProof_12] at hm
  have eqnsInProof_3 : w ((∏ k, u k) ^ 2 * (prodMemF D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (maxWronskianRatio D w u * pairedWronskianRatio D w (toFunInvFun i u))
        ((w (toFunInvFun i u 0 + toFunInvFun i u 1) / maxCoordinateValuation w (toFunInvFun i u)) ^ 7 * maxWronskianRatio D w u ^ 2 /
          smallerPairValuationRatio w (toFunInvFun i u) ^ 5)) (matrixIdentityEqToP D w δ (toFunInvFun i u) ^ 2) := by
    rcases max_choice (w (jjImpl D δ (toFunInvFun i u 1 / toFunInvFun i u 3) (toFunInvFun i u 2 / toFunInvFun i u 3)))
      (max (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (subringIdentity D (-u 1 / u 3))) (w (subringIdentity D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans coefficientNormInProof)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans hT2Impl)
  unfold Arithmetic.LevelSeven.isUnitIffEval Arithmetic.LevelSeven.maxNonnegative_2
  rw [hEquivIdentity_6, hjs]
  exact powLeMax_71 _ _ _ _ _ eqnsInProof_3

theorem subringIdentityIdentity_206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_233 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityEqZero_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNeInProof : ∀ i, u i ≠ 0) :
    u 0 * subringIdentity D (u 0 / u 3) + u 1 * subringIdentity D (u 1 / u 3) + u 2 * subringIdentity D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := hNeInProof 3
  have e : ∀ k, u k * subringIdentity D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := hNeInProof k
    unfold subringIdentity
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem subringIdentityIdentity_59 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    jjImpl D δ g h = δ g / (2 * g) * subringIdentity D h - δ h / (2 * h) * subringIdentity D g := by
  unfold jjImpl symbol subringIdentity
  field_simp

theorem valueEqZero_1144 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem mulLeOne_19 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem mulLeOne_37 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, valueEqZero_1144 w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem mulLeOne_31 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem addLeOne_10 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := mulLeOne_19 w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (mulLeOne_31 w δ hap h2) h1

theorem mulBoundInProof_499 {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem subLeMax_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (-g) (-h) - jjImpl D δ g h) ≤ max (w (subringIdentity D g)) (w (subringIdentity D h)) := by
  rw [subringIdentityIdentity_59 D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), subringIdentityIdentity_59 D δ hg hh,
    subringIdentityIdentity_233, subringIdentityIdentity_233]
  have e : δ (-g) / (2 * -g) * subringIdentity D h - δ (-h) / (2 * -h) * subringIdentity D g -
      (δ g / (2 * g) * subringIdentity D h - δ h / (2 * h) * subringIdentity D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * subringIdentity D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * subringIdentity D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((mulBoundInProof_499 w (mulLeOne_37 w δ hap h2 hg)).trans (le_max_left _ _))
    ((mulBoundInProof_499 w (mulLeOne_37 w δ hap h2 hh)).trans (le_max_right _ _))

theorem addLeMax_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ g⁻¹ (h / g) + jjImpl D δ g h) ≤ max (w (subringIdentity D (h / g))) (w (subringIdentity D g)) := by
  have hPrimrecSuccIdentity : subringIdentity D g⁻¹ = -subringIdentity D g := by
    unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have hPrimrecSuccIdentity_2 : subringIdentity D (h / g) = subringIdentity D h - subringIdentity D g := by
    rw [div_eq_mul_inv, subringIdentityIdentity_206 D hh (inv_ne_zero hg), hPrimrecSuccIdentity]
    ring
  have key : jjImpl D δ g⁻¹ (h / g) + jjImpl D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * subringIdentity D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * subringIdentity D g := by
    rw [subringIdentityIdentity_59 D δ (inv_ne_zero hg) (div_ne_zero hh hg), subringIdentityIdentity_59 D δ hg hh,
      hPrimrecSuccIdentity, hPrimrecSuccIdentity_2, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := addLeOne_10 w δ hap h2 hg
  exact Valuation.map_add_le w
    ((mulBoundInProof_499 w hi).trans (le_max_left _ _))
    ((mulBoundInProof_499 w (Valuation.map_add_le w
      (mulLeOne_19 w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem subringIdentityIdentity_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = maxCoordinateValuation w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * subringIdentity D (u i / u j) ^ 7) := by
  unfold Arithmetic.LevelSeven.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := hNeInProof 3
  field_simp

theorem unfoldArithmeticLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem powLeM_15 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem powLeM_11 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem mulLeM_5 {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem equivLePow_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : BoundMaxOfFnData w δ q) (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * maxWronskianRatio D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (h6Impl : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (hJImpl : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * jjImpl D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    isUnitIffEval w u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤
      M ^ 7 := by
  have hNeInProof := hu.ne
  have n0 := hNeInProof 0
  have n1 := hNeInProof 1
  have n2Impl := hNeInProof 2
  have toNNRealSubmodule := hNeInProof 3
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 toNNRealSubmodule
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)), h3]
    exact unfoldLeSupLe w u k
  have hpp := subringIdentityIdentity_104 D w u hNeInProof h3
  have hep := unfoldArithmeticLe D w u
  have permInProof_12 : prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold prodMemF
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hPrimrecSuccIdentity : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by rw [neg_div, subringIdentityIdentity_233]
  have hONonneg_2 : subringIdentity D (-u 0 / u 3) = subringIdentity D (u 0 / u 3) := by rw [neg_div, subringIdentityIdentity_233]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) toNNRealSubmodule
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) toNNRealSubmodule
  have hE : u 3 * (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      subringIdentity D (u 1 / u 3) * gam D u / u 2) =
      u 0 / u 3 * jjImpl D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * subringIdentity D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * subringIdentity D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) * (u 3 / u 2) +
      subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3) * (u 3 / u 2) := by
    rw [permInProof_12]
    unfold natDegreeIdentity gam
    rw [hPrimrecSuccIdentity, hONonneg_2]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      subringIdentity D (u 1 / u 3) * gam D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold isUnitIffEval
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have hPowEqBy_13 : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * subringIdentity D (u i / u j) ^ 7) ≤ maxWronskianRatio D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine powLeM_15 w _ _ _ M (powLeM_15 w _ _ _ M
    (powLeM_15 w _ _ _ M (powLeM_15 w _ _ _ M
    (powLeM_15 w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine powLeM_11 w _ _ _ M (le_of_eq ?_) hJImpl
    rw [Valuation.map_mul w (u 0 / u 3 * jjImpl D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * subringIdentity D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * subringIdentity D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine powLeM_11 w _ _ (u 0 / u 3 * subringIdentity D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact mulBoundInProof_499 w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * subringIdentity D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * subringIdentity D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * subringIdentity D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact mulLeM_5 w _ _ _ _ _ s _ M hPowEqBy_13 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * subringIdentity D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * subringIdentity D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine powLeM_11 w _ _ (u 0 / u 3 * subringIdentity D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact mulBoundInProof_499 w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * subringIdentity D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact mulLeM_5 w _ _ _ _ _ s _ M hPowEqBy_13 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * subringIdentity D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact mulLeM_5 w _ _ _ _ _ s _ M hPowEqBy_13 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * subringIdentity D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (subringIdentity D (u 1 / u 3) * subringIdentity D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * subringIdentity D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (mulBoundInProof_499 w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact h6Impl

theorem subringIdentityIdentity_88 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  by_cases hg : g = 0
  · simp [hg, subringIdentity]
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_135 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (subringIdentity D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (subringIdentity D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (subringIdentity D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (subringIdentity D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (subringIdentity D (u 2 / u 3)) ^ 7 := by
  have hpp := subringIdentityIdentity_104 D w u hNeInProof h3
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  have memComplSingletonIff_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have famCondition_2 : w (u 3 / u 3) = 1 := by rw [div_self (hNeInProof 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [memComplSingletonIff_2, famCondition_2, mul_one, one_mul]

theorem unfoldArithmeticEq_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], subringIdentityIdentity_88,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem valueEqZero_1081 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold Arithmetic.LevelSeven.pp
  rw [div_self (hNeInProof i)]
  simp [subringIdentity]

theorem nonnegativeEqMax_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio toFunInvFun
  rw [unfoldArithmeticEq, unfoldArithmeticEq]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem valuationNeZeroIffEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) (h0 : w (u 0) < maxCoordinateValuation w u)
    (hi : pairedWronskianRatio D w (toFunInvFun 1 u) < maxWronskianRatio D w u) : w (u 1) = maxCoordinateValuation w u := by
  have hNeInProof := hu.ne
  have toNNRealSubmodule := hNeInProof 3
  have n2Impl := hNeInProof 2
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 toNNRealSubmodule
  have hValuationEqMulLeOne : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ hValuationEqMulLeOne, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ hValuationEqMulLeOne, h3]
    exact lt_of_le_of_ne (unfoldLeSupLe w u 1) hb
  have hValueNeZero_27 : 0 < maxWronskianRatio D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨invPosCastPosLt, hNonnegativeEqKey_2, addIdentity_62, nonnegativeIdentity_3, hNonnegativeEqKey, hNonnegativeEqLeMaxRight⟩ := subringIdentityIdentity_135 D w u hNeInProof h2 h3
  have hep := unfoldArithmeticLe D w u
  rw [nonnegativeEqMax_5] at hi
  have hAddSubgroupBound : pp D w u 0 2 < maxWronskianRatio D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < maxWronskianRatio D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, subringIdentityIdentity_206 D hx (inv_ne_zero hy), subringIdentityIdentity_88]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hNeInProof k) toNNRealSubmodule
  have h01Impl : pp D w u 0 1 < maxWronskianRatio D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (subringIdentity D (u 0 / u 1)) ≤ max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [invPosCastPosLt]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (subringIdentity D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (subringIdentity D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * maxWronskianRatio D w u := by rw [← addIdentity_62]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hValueNeZero_27 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (subringIdentity D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * maxWronskianRatio D w u := by rw [← hNonnegativeEqKey]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hValueNeZero_27 hα
  have h23 : pp D w u 2 3 < maxWronskianRatio D w u := by
    have hs := subringIdentityEqZero_7 D u hu.eq hNeInProof
    have memComplSingletonIff_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * subringIdentity D (u 2 / u 3) =
        -(u 0 / u 3 * subringIdentity D (u 0 / u 3) + u 1 / u 3 * subringIdentity D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (subringIdentity D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * subringIdentity D (u 0 / u 3))) (w (u 1 / u 3 * subringIdentity D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, memComplSingletonIff_2, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [hNonnegativeEqLeMaxRight]
    rcases le_max_iff.1 ho with h | h
    · calc w (subringIdentity D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (subringIdentity D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * maxWronskianRatio D w u := by rw [← addIdentity_62]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hValueNeZero_27 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (subringIdentity D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * maxWronskianRatio D w u := by rw [← hNonnegativeEqKey]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < maxWronskianRatio D w u := mul_lt_of_lt_one_left hValueNeZero_27 (pow_lt_one₀ zero_le hβ (by norm_num))
  have hAddNeZero_2 : pp D w u 0 3 < maxWronskianRatio D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (subringIdentity D (u 0 / u 3)) ≤ max (w (subringIdentity D (u 0 / u 2))) (w (subringIdentity D (u 2 / u 3))) := by
      rw [e, subringIdentityIdentity_206 D (div_ne_zero (hNeInProof 0) (hNeInProof 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [addIdentity_62]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [hNonnegativeEqKey_2]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) hAddSubgroupBound
    · refine lt_of_le_of_lt ?_ h23
      rw [hNonnegativeEqLeMaxRight]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < maxWronskianRatio D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (subringIdentity D (u 1 / u 2)) ≤ max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) := by
      rw [e, subringIdentityIdentity_206 D (hX 1) (inv_ne_zero (hX 2)), subringIdentityIdentity_88, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [nonnegativeIdentity_3]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [hNonnegativeEqKey]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [hNonnegativeEqLeMaxRight]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have hallImpl : ∀ a b, pp D w u a b < maxWronskianRatio D w u := by
    have hs := unfoldArithmeticEq_6 D w u
    have hd := valueEqZero_1081 D w u hNeInProof
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact hValueNeZero_27)
      | exact h01Impl | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact h01Impl | exact hAddSubgroupBound | exact hAddNeZero_2 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := hallImpl c.1 c.2
  unfold Arithmetic.LevelSeven.maxWronskianRatio at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem subringIdentityBound_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * maxWronskianRatio D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * subringIdentity D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * subringIdentity D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * subringIdentity D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * subringIdentity D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have n2Impl := hNeInProof 2
  have toNNRealSubmodule := hNeInProof 3
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 toNNRealSubmodule
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)), h3]
    exact unfoldLeSupLe w u 0
  have hpp := subringIdentityIdentity_104 D w u hNeInProof h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * subringIdentity D (u i / u j) ^ 7) ≤ maxWronskianRatio D w u := by
    intro i j
    rw [← hpp]
    exact unfoldArithmeticLe D w u i j
  have hPowEqBy_13 : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * subringIdentity D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * subringIdentity D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * subringIdentity D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact mulLeM_5 w _ _ _ _ _ s _ M hPowEqBy_13 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * subringIdentity D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * subringIdentity D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact mulLeM_5 w _ _ _ _ _ s _ M hPowEqBy_13 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * subringIdentity D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * subringIdentity D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * subringIdentity D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact mulLeM_5 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * subringIdentity D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * subringIdentity D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * subringIdentity D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact mulLeM_5 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem powLeM_7 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNeInProof : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have toNNRealSubmodule := hNeInProof 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem powLeM_4 {F : Type} [Field F] (w : Valuation F Γ) (c a z z1Impl z2Impl : F) (M : Γ)
    (h : w z ≤ max (w z1Impl) (w z2Impl)) (h1 : w (c * (a * z1Impl ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * z2Impl ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine powLeM_11 w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm z1Impl h' h1
  · exact hm z2Impl h' h2

theorem powIdentity_495 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = maxCoordinateValuation w u) (σ : Equiv.Perm (Fin 4)) :
    matrixIdentityEqToP D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have toNNRealSubmodule := hNeInProof 3
  unfold Arithmetic.LevelSeven.matrixIdentityEqToP
  rw [leAntisymmUnfoldEq_2, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem powBoundInProof_1465 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (maxWronskianRatio D w v * pairedWronskianRatio D w v)
      ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5)) (maxNonnegative D w δ v ^ 2)) :
    x ^ 7 ≤ maxNonnegative_2 D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rcases le_total (max (maxWronskianRatio D w v * pairedWronskianRatio D w v)
      ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5)) (maxNonnegative D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (maxWronskianRatio D w v * pairedWronskianRatio D w v)
        ((w (v 0 + v 1) / maxCoordinateValuation w v) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem powIdentity_619 {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem powLeM_19 {F : Type} [Field F] (w : Valuation F Γ) (c a z z1Impl z2Impl powMemAddSubmonoid : F) (M : Γ)
    (h : w z ≤ max (w z1Impl) (max (w z2Impl) (w powMemAddSubmonoid))) (h1 : w (c * (a * z1Impl ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * z2Impl ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * powMemAddSubmonoid ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact powLeM_4 w c a z z1Impl z1Impl M (le_max_of_le_left h') h1 h1
  · exact powLeM_4 w c a z z2Impl powMemAddSubmonoid M h' h2 h3

theorem maxBound_212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) :
    w (jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3)))) := by
  have hn := subLeMax_26 D w δ hap h2 (div_ne_zero (hNeInProof 1) (hNeInProof 3))
    (div_ne_zero (hNeInProof 0) (hNeInProof 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (jjImpl D δ (-u 1 / u 3) (-u 0 / u 3)) (jjImpl D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem equivBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (ofMulPow_2 : (2 : F) ≠ 0)
    (hi : pairedWronskianRatio D w u < maxWronskianRatio D w u) (hnn : ¬ CondSuccCondition D w u) (h0 : w (u 0) < maxCoordinateValuation w u)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) :
    isUnitIffEval w u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤
      maxNonnegative_2 D w δ u := by
  have hNeInProof := hu.ne
  have n0 := hNeInProof 0
  have n1 := hNeInProof 1
  have toNNRealSubmodule := hNeInProof 3
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 toNNRealSubmodule
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)), h3]
    exact unfoldLeSupLe w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hNeInProof k) toNNRealSubmodule
  have hep := unfoldArithmeticLe D w u
  have hpp := subringIdentityIdentity_104 D w u hNeInProof h3
  have hmxImpl : max (w (u 0)) (w (u 1)) ≤ maxCoordinateValuation w u := max_le (unfoldLeSupLe w u 0) (unfoldLeSupLe w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold CondSuccCondition at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (hmxImpl.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have hMaxIdentity_32 : smallerPairValuationRatio w u = max (w (u 0)) (w (u 1)) / maxCoordinateValuation w u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [h2, h3, max_self, min_eq_left hmxImpl]
  have hscImpl : w (u 0 + u 1) / maxCoordinateValuation w u = smallerPairValuationRatio w u := by rw [hMaxIdentity_32, hbe]
  have hScNeZero : smallerPairValuationRatio w u ≠ 0 := by
    rw [← hscImpl]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ smallerPairValuationRatio w u := by
    intro k hk
    rw [map_div₀, h3, hMaxIdentity_32]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : maxNonnegative D w δ u = matrixIdentityEqToP D w δ (existsFrameFlat u) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have valuationCondition_95 : existsFrameFlat u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne]
  have hjk : maxNonnegative D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      jjImpl D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, valuationCondition_95, powIdentity_495 D w δ u hNeInProof h3]
    rfl
  set M := max (max (maxWronskianRatio D w u * pairedWronskianRatio D w u)
    ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5)) (maxNonnegative D w δ u ^ 2) with hMdefImpl
  have hM : (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hscImpl, powIdentity_619 hScNeZero]
  have hMaxEqBy_20 : ∀ a b, a ≤ maxWronskianRatio D w u → b ≤ pairedWronskianRatio D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have hNonnegativeEqUnfold : pp D w u 0 1 ≤ pairedWronskianRatio D w u := by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_left _ _
  have hNonnegativeEqUnfold_3 : pp D w u 2 3 ≤ pairedWronskianRatio D w u := by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨hProdUnivFourIdentity, subalgebraSubmoduleMatrix, -, -⟩ := subringIdentityBound_23 D w u hNeInProof h2 h3 (smallerPairValuationRatio w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := powLeM_7 w u hNeInProof (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) (maxNonnegative D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have mulVecMulVecMulVecSmulMem : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * subringIdentity D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * subringIdentity D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * subringIdentity D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * subringIdentity D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact hMaxEqBy_20 _ _ (hep 0 1) hNonnegativeEqUnfold
  have hinv := addLeMax_36 D w δ hap ofMulPow_2 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ toNNRealSubmodule] at hinv
  have hJ2 : w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (jjImpl D δ (u 3 / u 1) (u 0 / u 1)) (jjImpl D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have mvPolynomialInl := powLeM_19 w _ _ _ _ _ _ M hJ2 gj mulVecMulVecMulVecSmulMem subalgebraSubmoduleMatrix
  have minSqrt := powLeM_19 w _ _ _ _ _ _ M (maxBound_212 D w δ hap ofMulPow_2 u hNeInProof)
    mvPolynomialInl subalgebraSubmoduleMatrix hProdUnivFourIdentity
  exact (equivLePow_3 D u hu w δ q hfr h2 h3 (smallerPairValuationRatio w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (hMaxEqBy_20 _ _ (hep 1 3) hNonnegativeEqUnfold) (hMaxEqBy_20 _ _ (hep 1 3) hNonnegativeEqUnfold_3) minSqrt).trans
    (powBoundInProof_1465 D w δ u M le_rfl)

theorem equivBound_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (ofMulPow_2 : (2 : F) ≠ 0)
    (hnn : ¬ CondSuccCondition D w (toFunInvFun 2 u)) (h0 : w (u 0) < maxCoordinateValuation w u)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) :
    isUnitIffEval w u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤
      maxNonnegative_2 D w δ (toFunInvFun 2 u) := by
  have hNeInProof := hu.ne
  have toNNRealSubmodule := hNeInProof 3
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 toNNRealSubmodule
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)), h3]
    exact unfoldLeSupLe w u k
  have hep := unfoldArithmeticLe D w u
  have hvImpl : toFunInvFun 2 u = u ∘ Equiv.swap 1 3 := rfl
  have hEquivIdentity_9 : maxCoordinateValuation w (toFunInvFun 2 u) = maxCoordinateValuation w u := by rw [hvImpl, leAntisymmUnfoldEq_2]
  have hEquivIdentity_6 : maxWronskianRatio D w (toFunInvFun 2 u) = maxWronskianRatio D w u := by rw [hvImpl, leAntisymmUnfoldEq_3]
  have hv0Impl : toFunInvFun 2 u 0 = u 0 := rfl
  have hv1 : toFunInvFun 2 u 1 = u 3 := rfl
  have hv2Impl : toFunInvFun 2 u 2 = u 2 := rfl
  have hOneIdentity_14 : toFunInvFun 2 u 3 = u 1 := rfl
  have hsum : w (toFunInvFun 2 u 0 + toFunInvFun 2 u 1) = maxCoordinateValuation w u := by
    rw [hv0Impl, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : smallerPairValuationRatio w (toFunInvFun 2 u) = 1 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hEquivIdentity_9, hv0Impl, hv1, hv2Impl, hOneIdentity_14, h3, h2, max_eq_right h0.le, max_eq_left (unfoldLeSupLe w u 1),
      min_self, div_self hN]
  have hscImpl : w (toFunInvFun 2 u 0 + toFunInvFun 2 u 1) / maxCoordinateValuation w (toFunInvFun 2 u) = smallerPairValuationRatio w (toFunInvFun 2 u) := by
    rw [hscv, hsum, hEquivIdentity_9, div_self hN]
  have hScNeZero : smallerPairValuationRatio w (toFunInvFun 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : maxNonnegative D w δ (toFunInvFun 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      jjImpl D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hnn, if_neg (by rw [hv0Impl, hEquivIdentity_9]; exact ne_of_lt h0)]
    have valuationCondition_95 : existsFrameFlat (toFunInvFun 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [valuationCondition_95, powIdentity_495 D w δ u hNeInProof h3]
    rfl
  set M := max (max (maxWronskianRatio D w (toFunInvFun 2 u) * pairedWronskianRatio D w (toFunInvFun 2 u))
    ((w (toFunInvFun 2 u 0 + toFunInvFun 2 u 1) / maxCoordinateValuation w (toFunInvFun 2 u)) ^ 7 * maxWronskianRatio D w (toFunInvFun 2 u) ^ 2 /
      smallerPairValuationRatio w (toFunInvFun 2 u) ^ 5)) (maxNonnegative D w δ (toFunInvFun 2 u) ^ 2) with hMdefImpl
  have hM : (1 * maxWronskianRatio D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hscImpl, powIdentity_619 hScNeZero, hscv, hEquivIdentity_6]
  have hPDvdM : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨hProdUnivFourIdentity, subalgebraSubmoduleMatrix, -, -⟩ := subringIdentityBound_23 D w u hNeInProof h2 h3 1 M (hle 0) (hle 1) hM
  have gj := powLeM_7 w u hNeInProof (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) (maxNonnegative D w δ (toFunInvFun 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have minSqrt := powLeM_19 w _ _ _ _ _ _ M (maxBound_212 D w δ hap ofMulPow_2 u hNeInProof)
    gj subalgebraSubmoduleMatrix hProdUnivFourIdentity
  exact (equivLePow_3 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (hPDvdM _ _ _ _) (hPDvdM _ _ _ _)
    minSqrt).trans (powBoundInProof_1465 D w δ (toFunInvFun 2 u) M le_rfl)

theorem equivBound_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (ofMulPow_2 : (2 : F) ≠ 0)
    (hi : pairedWronskianRatio D w (toFunInvFun 1 u) < maxWronskianRatio D w u) (hnn : ¬ CondSuccCondition D w (toFunInvFun 1 u)) (h0 : w (u 0) < maxCoordinateValuation w u)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u)
    (hK : w (u 1 * jjImpl D δ (u 1 / u 3) (u 0 / u 3) + u 2 * jjImpl D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * subringIdentity D (u 0 / u 3))) :
    isUnitIffEval w u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤
      maxNonnegative_2 D w δ (toFunInvFun 1 u) := by
  have hNeInProof := hu.ne
  have n1 := hNeInProof 1
  have n2Impl := hNeInProof 2
  have toNNRealSubmodule := hNeInProof 3
  have hN : maxCoordinateValuation w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 toNNRealSubmodule
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 toNNRealSubmodule)), h3]
    exact unfoldLeSupLe w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hNeInProof k) toNNRealSubmodule
  have hep := unfoldArithmeticLe D w u
  have hb := valuationNeZeroIffEq_5 D u hu w h2 h3 h0 hi
  have hvImpl : toFunInvFun 1 u = u ∘ Equiv.swap 1 2 := rfl
  have hEquivIdentity_9 : maxCoordinateValuation w (toFunInvFun 1 u) = maxCoordinateValuation w u := by rw [hvImpl, leAntisymmUnfoldEq_2]
  have hEquivIdentity_6 : maxWronskianRatio D w (toFunInvFun 1 u) = maxWronskianRatio D w u := by rw [hvImpl, leAntisymmUnfoldEq_3]
  have hv0Impl : toFunInvFun 1 u 0 = u 0 := rfl
  have hv1 : toFunInvFun 1 u 1 = u 2 := rfl
  have hv2Impl : toFunInvFun 1 u 2 = u 1 := rfl
  have hOneIdentity_14 : toFunInvFun 1 u 3 = u 3 := rfl
  have hsum : w (toFunInvFun 1 u 0 + toFunInvFun 1 u 1) = maxCoordinateValuation w u := by
    rw [hv0Impl, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : smallerPairValuationRatio w (toFunInvFun 1 u) = 1 := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hEquivIdentity_9, hv0Impl, hv1, hv2Impl, hOneIdentity_14, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have hscImpl : w (toFunInvFun 1 u 0 + toFunInvFun 1 u 1) / maxCoordinateValuation w (toFunInvFun 1 u) = smallerPairValuationRatio w (toFunInvFun 1 u) := by
    rw [hscv, hsum, hEquivIdentity_9, div_self hN]
  have hScNeZero : smallerPairValuationRatio w (toFunInvFun 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : maxNonnegative D w δ (toFunInvFun 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      jjImpl D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hnn, if_neg (by rw [hv0Impl, hEquivIdentity_9]; exact ne_of_lt h0)]
    have valuationCondition_95 : existsFrameFlat (toFunInvFun 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [valuationCondition_95, powIdentity_495 D w δ u hNeInProof h3]
    rfl
  set M := max (max (maxWronskianRatio D w (toFunInvFun 1 u) * pairedWronskianRatio D w (toFunInvFun 1 u))
    ((w (toFunInvFun 1 u 0 + toFunInvFun 1 u 1) / maxCoordinateValuation w (toFunInvFun 1 u)) ^ 7 * maxWronskianRatio D w (toFunInvFun 1 u) ^ 2 /
      smallerPairValuationRatio w (toFunInvFun 1 u) ^ 5)) (maxNonnegative D w δ (toFunInvFun 1 u) ^ 2) with hMdefImpl
  have hM : (1 * maxWronskianRatio D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [hscImpl, powIdentity_619 hScNeZero, hscv, hEquivIdentity_6]
  have hPDvdM : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨hProdUnivFourIdentity, subalgebraSubmoduleMatrix, hSubgroupEquiv_2, subgroupEquiv_10⟩ := subringIdentityBound_23 D w u hNeInProof h2 h3 1 M (hle 0) (hle 1) hM
  have gj := powLeM_7 w u hNeInProof (jjImpl D δ (u 3 / u 2) (u 0 / u 2)) (maxNonnegative D w δ (toFunInvFun 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := addLeMax_36 D w δ hap ofMulPow_2 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ toNNRealSubmodule] at hinv
  have hJ2 : w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (subringIdentity D (u 0 / u 2))) (w (subringIdentity D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (jjImpl D δ (u 3 / u 2) (u 0 / u 2)) (jjImpl D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have hSubgroupEquivIdentity_3 := powLeM_19 w _ _ _ _ _ _ M hJ2 gj hSubgroupEquiv_2 subgroupEquiv_10
  have hJ1 : w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)))
      (w (subringIdentity D (u 0 / u 3))) := by
    have e : jjImpl D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * jjImpl D δ (u 1 / u 3) (u 0 / u 3) + u 2 * jjImpl D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * jjImpl D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * jjImpl D δ (u 1 / u 3) (u 0 / u 3) + u 2 * jjImpl D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (subringIdentity D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * jjImpl D δ (u 2 / u 3) (u 0 / u 3)) =
        w (jjImpl D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have mvPolynomialInl := powLeM_4 w _ _ _ _ _ M hJ1 hSubgroupEquivIdentity_3 hProdUnivFourIdentity
  have minSqrt := powLeM_19 w _ _ _ _ _ _ M (maxBound_212 D w δ hap ofMulPow_2 u hNeInProof)
    mvPolynomialInl subalgebraSubmoduleMatrix hProdUnivFourIdentity
  exact (equivLePow_3 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (hPDvdM _ _ _ _) (hPDvdM _ _ _ _)
    minSqrt).trans (powBoundInProof_1465 D w δ (toFunInvFun 1 u) M le_rfl)

theorem equivIdentity_29 : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    isUnitIffEval w u (u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) ≤ maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' h3Impl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hDivXIdentity : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hDivXIdentity with rfl | rfl | rfl
  · have e : toFunInvFun 0 u = u := uIdentity_48 u
    rw [e] at hi ⊢
    exact equivBound_7 D u hu w δ q hap hfr ofMulPow_2 hi (e ▸ hnn 0) h0 h2' h3Impl
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (equivSumComp D u hu _) w δ q h2 hap hfr
      (by rw [leAntisymmUnfoldEq_2]; exact h3Impl)).1
    exact equivBound_5 D u hu w δ q hap hfr ofMulPow_2 hi (hnn 1) h0 h2' h3Impl hK
  · exact equivBound_3 D u hu w δ q hap hfr ofMulPow_2 (hnn 2) h0 h2' h3Impl

theorem ltOrGtOfNeValuationEq_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem subringIdentityIdentity_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (a * b) = subringIdentity D a + subringIdentity D b := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_205 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    subringIdentity D (a / b) = subringIdentity D (a / c) + subringIdentity D (c / b) := by
  rw [← subringIdentityIdentity_45 D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem subringIdentityIdentity_194 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  have h := subringIdentityIdentity_205 D ha ha hb
  rw [div_self ha] at h
  have h1 : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  rw [h1] at h
  linear_combination -h

theorem unfoldArithmeticEq_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [subringIdentityIdentity_194 D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-subringIdentity D (u i / u j)) ^ 7 = -(u i * u j * subringIdentity D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem subringIdentityLeMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (subringIdentity D (u i / u j)) ^ 7 ≤
      max (w (subringIdentity D (u i / u k)) ^ 7) (w (subringIdentity D (u k / u j)) ^ 7) := by
  rw [subringIdentityIdentity_205 D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (subringIdentity D (u i / u k)) (subringIdentity D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (subringIdentity D (u i / u k))) (w (subringIdentity D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem mStrictBound_5 {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (h01Impl : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have hslImpl : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have h10Impl := hslImpl 0 1 h01Impl
  have hallImpl : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨hAddSubgroupBound, h13⟩ | ⟨hAddNeZero_2, h12⟩
    · exact ⟨hAddSubgroupBound, h13, tr 0 3 1 h01Impl h13, tr 1 2 0 h10Impl hAddSubgroupBound⟩
    · exact ⟨tr 0 2 1 h01Impl h12, tr 1 3 0 h10Impl hAddNeZero_2, hAddNeZero_2, h12⟩
  obtain ⟨hAddSubgroupBound, h13, hAddNeZero_2, h12⟩ := hallImpl
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (hslImpl i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact hslImpl _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (hslImpl _ _ (by assumption))

theorem equivIdentity_38 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem equivPerm_57 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem equivIdentity_50 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem equivIdentity_35 : Val fun D u w _ _ => CondSuccCondition D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (CondSuccCondition D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, CondSuccCondition D w (toFunInvFun j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ algebraMapInProof_146
  have hNeInProof := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := ltOrGtOfNeValuationEq_2 w hN.2.1
  have hMapDivIdentity_3 : w (u 2) = w (u 3) := by
    apply ltOrGtOfNeValuationEq_2 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have s3Impl : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have hEquivEqBy_3 : CondSuccCondition D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [leAntisymmUnfoldEq_3]
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [unfoldArithmeticEq, unfoldArithmeticEq, s0, s1, s2, s3Impl, unfoldArithmeticEq_16 D w u hNeInProof 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, s3Impl]
      rw [hMapDivIdentity_3]
      exact hN.2.2
  refine ⟨fun hSpectralNormIdentity => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact equivIdentity_38 σ algebraMapInProof_146 h1
    · exfalso
      have hc := equivPerm_57 σ algebraMapInProof_146 h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := hSpectralNormIdentity.2.1
        simp only [Function.comp_apply, algebraMapInProof_146] at h
        exact ltOrGtOfNeValuationEq_2 w h
      have hValuationIdentity_24 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', hMapDivIdentity_3]
      have hOfMulPow : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact hValuationIdentity_24.symm
        · exact hMapDivIdentity_3.symm.trans hValuationIdentity_24.symm
      have hA : maxCoordinateValuation w u = w (u 0) := by
        refine le_antisymm ?_ (unfoldLeSupLe w u 0)
        unfold maxCoordinateValuation
        exact Finset.sup_le fun i _ => (hOfMulPow i).le
      have hA0Impl : maxCoordinateValuation w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
      have hpp : ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
        intro i j
        unfold Arithmetic.LevelSeven.pp
        rw [map_mul, map_mul, map_pow, hOfMulPow i, hOfMulPow j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hA0Impl)
      have hfsImpl : ∀ i j, w (subringIdentity D (u i / u j)) ^ 7 = w (subringIdentity D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, unfoldArithmeticEq_16 D w u hNeInProof]
      have hN1 := hN.1
      unfold Arithmetic.LevelSeven.pairedWronskianRatio at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := hSpectralNormIdentity.1
      rw [leAntisymmUnfoldEq_3] at hσ1
      unfold Arithmetic.LevelSeven.pairedWronskianRatio at hσ1
      rw [unfoldArithmeticEq, unfoldArithmeticEq, algebraMapInProof_146, max_lt_iff] at hσ1
      have hp : (w (subringIdentity D (u 0 / u 2)) ^ 7 < maxWronskianRatio D w u ∧ w (subringIdentity D (u 1 / u 3)) ^ 7 < maxWronskianRatio D w u) ∨
          (w (subringIdentity D (u 0 / u 3)) ^ 7 < maxWronskianRatio D w u ∧ w (subringIdentity D (u 1 / u 2)) ^ 7 < maxWronskianRatio D w u) := by
        rcases hc with ⟨e1, ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩⟩ | ⟨e1, ⟨e2, e3Impl⟩ | ⟨e2, e3Impl⟩⟩ <;>
          rw [e1, e2, e3Impl, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [hfsImpl]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [hfsImpl]; exact hσ1.2⟩
      have key := mStrictBound_5 (f := fun i j => w (subringIdentity D (u i / u j)) ^ 7) (M := maxWronskianRatio D w u)
        hfsImpl (fun i j k => subringIdentityLeMax_6 D w u hNeInProof i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : maxWronskianRatio D w u = pp D w u c.1 c.2 := by
        unfold Arithmetic.LevelSeven.maxWronskianRatio
        exact hc'
      have hk : w (subringIdentity D (u c.1 / u c.2)) ^ 7 < maxWronskianRatio D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := equivIdentity_50 σ algebraMapInProof_146
    refine ⟨j, ?_⟩
    have e : toFunInvFun j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold toFunInvFun
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact hEquivEqBy_3

theorem powBoundInProof_1647 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : isUnitIffEval w u (Δ / u 0) ≤ w 2 ^ 49 * isUnitIffEval w u (m / u 0) := by
  unfold isUnitIffEval
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace valGtGam

theorem mapMulMulLeMulIffOfPosRightLe {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem subringIdentityBound_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, jjImpl D δ h g = -jjImpl D δ g h) ∧ (∀ g, jjImpl D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h)) ∧
    (∀ h, h ≠ 0 → w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * jjImpl D δ (1 + g) h - g * jjImpl D δ g h) ≤ w (subringIdentity D h)) := by
  obtain ⟨haddImpl, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at haddImpl hmul
  have h0 : δ 0 = 0 := by
    have := haddImpl 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (haddImpl 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
    intro h hh
    refine mapMulMulLeMulIffOfPosRightLe w _ _ 2 h2 ?_
    have e : jjImpl D δ (-1) h * 2 = -δ (-1) * subringIdentity D h := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (subringIdentity D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [jjImpl, symbol]
    ring
  · simp [jjImpl, symbol]
  · refine mapMulMulLeMulIffOfPosRightLe w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) * (2 * (g * g')) =
        subringIdentity D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine mapMulMulLeMulIffOfPosRightLe w _ _ 2 h2 ?_
      have e : ((1 + g) * jjImpl D δ (1 + g) h - g * jjImpl D δ g h) * 2 =
          (δ (1 + g) - δ g) * subringIdentity D h := by
        simp only [jjImpl, symbol, subringIdentity, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (subringIdentity D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (haddImpl 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem subringIdentityBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (hb0Impl : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * jjImpl D δ V b) ≤ M) (hM2 : w (b * subringIdentity D V) ≤ M)
    (hM3 : w (subringIdentity D X) ≤ M) :
    w (b * subringIdentity D (-V)) ≤ M ∧ w (b * subringIdentity D b) ≤ M ∧ w (b * subringIdentity D (1 + b)) ≤ M ∧
    w (b * jjImpl D δ (-V) b) ≤ M ∧ w (b * jjImpl D δ b (-V)) ≤ M ∧
    w (b * jjImpl D δ (1 + b) (-V)) ≤ M ∧ w (b * jjImpl D δ (-V) (1 + b)) ≤ M ∧
    w (b * jjImpl D δ (1 + b) b) ≤ M ∧ w (b * jjImpl D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, hself, haddImpl, hneg, hshift⟩ := subringIdentityBound_27 D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have hMulEqLeMulOfOneLeLeft_4 : w b ≤ 1 := hb.le
  have hAddNeDivNeZero : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have hClosedBallMembership : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact hAddNeDivNeZero hX
  have hValuationIdentity_7 : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have hSubringIdentityIdentity_34 : ∀ g : F, subringIdentity D (-g) = subringIdentity D g := by
    intro g
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
  have hDb : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have hSubringIdentityIdentity_8 : b * subringIdentity D b = D b := by
    unfold subringIdentity
    field_simp
  have hDX : D X = X * subringIdentity D X := by
    unfold subringIdentity
    field_simp
  have e2 : w (b * subringIdentity D b) ≤ M := by
    rw [hSubringIdentityIdentity_8, hDb, w.map_neg, hDX, map_mul, hValuationIdentity_7, one_mul]
    exact hM3
  have e1 : w (b * subringIdentity D (-V)) ≤ M := by
    rw [hSubringIdentityIdentity_34]
    exact hM2
  have hSubringIdentityEqAdd_4 : subringIdentity D (1 + b) = D b / (1 + b) := by
    unfold subringIdentity
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have e3Impl : w (b * subringIdentity D (1 + b)) ≤ M := by
    calc w (b * subringIdentity D (1 + b)) = w b * w (b * subringIdentity D b) := by
          rw [hSubringIdentityEqAdd_4, hSubringIdentityIdentity_8, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * subringIdentity D b) := mul_le_of_le_one_left' hMulEqLeMulOfOneLeLeft_4
      _ ≤ M := e2
  have hdiff : w (jjImpl D δ (-V) b - jjImpl D δ V b) ≤ w (subringIdentity D b) := by
    have hA := haddImpl (-1) V b (neg_ne_zero.mpr one_ne_zero) hV hb0Impl
    have hB := hneg b hb0Impl
    rw [show jjImpl D δ (-V) b - jjImpl D δ V b =
      (jjImpl D δ ((-1) * V) b - jjImpl D δ (-1) b - jjImpl D δ V b) + jjImpl D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have e4 : w (b * jjImpl D δ (-V) b) ≤ M := by
    rw [show b * jjImpl D δ (-V) b = b * (jjImpl D δ (-V) b - jjImpl D δ V b) + b * jjImpl D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (jjImpl D δ (-V) b - jjImpl D δ V b)) ≤ w b * w (subringIdentity D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * subringIdentity D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have e5 : w (b * jjImpl D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact e4
  have key : ∀ h : F, h ≠ 0 → w (b * subringIdentity D h) ≤ M → w (b * jjImpl D δ b h) ≤ M →
      w (b * jjImpl D δ (1 + b) h) ≤ M := by
    intro h hh hom hjj
    have hS := hshift b h hb0Impl hh hMulEqLeMulOfOneLeLeft_4
    have hw : w (b * jjImpl D δ (1 + b) h) = w (b * ((1 + b) * jjImpl D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * jjImpl D δ (1 + b) h) =
      b * ((1 + b) * jjImpl D δ (1 + b) h - b * jjImpl D δ b h) + b * (b * jjImpl D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * jjImpl D δ (1 + b) h - b * jjImpl D δ b h)) ≤ w b * w (subringIdentity D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * subringIdentity D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' hMulEqLeMulOfOneLeLeft_4).trans hjj
  have e6 := key (-V) (neg_ne_zero.mpr hV) e1 e5
  have e8 := key b hb0Impl e2 (by rw [hself, mul_zero, map_zero]; exact zero_le)
  have e7Impl : w (b * jjImpl D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact e6
  have intermediateFieldIndepConditionMap : w (b * jjImpl D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact e8
  exact ⟨e1, e2, e3Impl, e4, e5, e6, e7Impl, e8, intermediateFieldIndepConditionMap⟩


theorem valEqSubringIdentity : Val fun D u w δ _ => CondSuccCondition D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * subringIdentity D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * subringIdentity D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hMap_2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb0Impl : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, e3Impl, e4, e5, e6, e7Impl, e8, intermediateFieldIndepConditionMap⟩ := subringIdentityBound_7 D w δ hap hMap_2
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))) hb0Impl hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, e3Impl, e4, e5, e6, e7Impl, e8, intermediateFieldIndepConditionMap⟩

theorem subringIdentityIdentity_144 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = -subringIdentity D (y / x) := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_153 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem valGtSubringIdentity_5 : Val fun D u w δ _ => CondSuccCondition D w u →
    w (((u 0 + u 1) / u 3) * subringIdentity D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * subringIdentity D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * jjImpl D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, hOfMulPow_7, hU, hbbImpl, -, -, hOfMulPow_6, hOfMulPow_11, -, hj1b, -⟩ :=
    valEqSubringIdentity K F D u hu w δ q h2 hap hfr hN
  have hRootNeValuation : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, hself, haddImpl, hneg, -⟩ := subringIdentityBound_27 D w δ hap hRootNeValuation
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have complexInProof_10 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hWne : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have hAddDistinct_17 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at hOfMulPow_7
    exact zero_ne_one hOfMulPow_7
  have hbW : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have hSubringIdentityIdentity_13 : subringIdentity D (u 3 / u 2) = -subringIdentity D (u 2 / u 3) :=
    subringIdentityIdentity_144 D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with hBEqMatrix
  set U := -u 1 / u 3 with hUdef
  set W := u 3 / u 2 with hWdef
  set M := max (w (b * jjImpl D δ (u 1 / u 3) b))
    (max (w (b * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with hM
  have hC : w (subringIdentity D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have hMulIdentity_298 : w (b * jjImpl D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have hMulIdentity_351 : w (b * jjImpl D δ (-1) b) ≤ M := (hmul _ _ (hneg b complexInProof_10)).trans hbbImpl
  have g1 : w (b * subringIdentity D W) ≤ M := by
    rw [hSubringIdentityIdentity_13, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * subringIdentity D (b * W)) ≤ M := by
    rw [subringIdentityIdentity_153 D b W complexInProof_10 hWne, mul_add]
    exact Valuation.map_add_le _ hbbImpl g1
  have continuousLinearMapInProof : w (b * jjImpl D δ W U) ≤ M := by
    have e : b * jjImpl D δ W U = b * jjImpl D δ (-1) U - b * jjImpl D δ (1 + b) U -
        b * (jjImpl D δ ((1 + b) * W) U - jjImpl D δ (1 + b) U - jjImpl D δ W U) := by
      rw [hbW]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hMulIdentity_298 hOfMulPow_11)
      ((hmul _ _ (haddImpl _ _ _ hAddDistinct_17 hWne hUne)).trans hU)
  have subgroupInProof_2 : w (b * jjImpl D δ W b) ≤ M := by
    have e : b * jjImpl D δ W b = b * jjImpl D δ (-1) b - b * jjImpl D δ (1 + b) b -
        b * (jjImpl D δ ((1 + b) * W) b - jjImpl D δ (1 + b) b - jjImpl D δ W b) := by
      rw [hbW]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hMulIdentity_351 hj1b)
      ((hmul _ _ (haddImpl _ _ _ hAddDistinct_17 hWne complexInProof_10)).trans hbbImpl)
  have decayLog : w (b * jjImpl D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact subgroupInProof_2
  have liftExistsNatGe : w (b * jjImpl D δ U (b * W)) ≤ M := by
    have e : b * jjImpl D δ U (b * W) = -(b * jjImpl D δ b U + b * jjImpl D δ W U +
        b * (jjImpl D δ (b * W) U - jjImpl D δ b U - jjImpl D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ hOfMulPow_6 continuousLinearMapInProof)
      ((hmul _ _ (haddImpl _ _ _ complexInProof_10 hWne hUne)).trans hU)
  have impLieMem : w (b * jjImpl D δ W (b * W)) ≤ M := by
    have e : b * jjImpl D δ W (b * W) = -(b * jjImpl D δ b W +
        b * (jjImpl D δ (b * W) W - jjImpl D δ b W - jjImpl D δ W W)) := by
      rw [hanti (b * W) W, hself W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ decayLog ((hmul _ _ (haddImpl _ _ _ complexInProof_10 hWne hWne)).trans g1)
  exact ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem⟩

theorem subringIdentityIdentity_177 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x * y) = subringIdentity D x + subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem unfoldSymbolEq_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : natDegreeIdentity D δ q x y = natDegreeIdentity D δ q y x := by
  unfold natDegreeIdentity jjImpl symbol
  ring

theorem gamEqPow_2 : submonoidEnd_2 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 * ((natDegreeIdentity D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - natDegreeIdentity D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - natDegreeIdentity D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (natDegreeIdentity D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - natDegreeIdentity D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2)) +
      (natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2) - subringIdentity D (u 3 / u 2) ^ 2) -
      (natDegreeIdentity D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (-1) (-u 1 / u 3) - subringIdentity D (-u 1 / u 3) ^ 2) -
      (natDegreeIdentity D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - natDegreeIdentity D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - natDegreeIdentity D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (natDegreeIdentity D δ q (-1) ((u 0 + u 1) / u 3) - subringIdentity D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * natDegreeIdentity D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3) * (subringIdentity D ((u 0 + u 1) / u 3) - subringIdentity D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * natDegreeIdentity D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * natDegreeIdentity D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * subringIdentity D ((u 0 + u 1) / u 3) * (subringIdentity D ((u 0 + u 1) / u 3) - subringIdentity D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (natDegreeIdentity D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - subringIdentity D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * subringIdentity D (-u 1 / u 3) * (subringIdentity D (-u 1 / u 3) - subringIdentity D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * subringIdentity D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h01Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : gam_3 D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * natDegreeIdentity D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * subringIdentity D (-u 1 / u 2) *
          (subringIdentity D ((u 0 + u 1) / u 2) - subringIdentity D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold gam_3
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have hbW : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, hbW, hUW, hm1]
  dsimp only [gam_3]
  set b := (u 0 + u 1) / u 3 with hBEqMatrix
  set U := -u 1 / u 3 with hUdef
  set W := u 3 / u 2 with hWdef
  have hb0Impl : b ≠ 0 := div_ne_zero h01Impl h3
  have hU0Impl : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have hPolynomialGtAlgebraMap : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have hDW : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have hSubringIdentityIdentity_13 : subringIdentity D W = -(b * subringIdentity D b) / (1 + b) := by
    unfold subringIdentity
    rw [hDW]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [subringIdentityIdentity_177 D U W hU0Impl hPolynomialGtAlgebraMap, subringIdentityIdentity_177 D b W hb0Impl hPolynomialGtAlgebraMap, hSubringIdentityIdentity_13,
    unfoldSymbolEq_7 D δ q (b * W) U, unfoldSymbolEq_7 D δ q (b * W) W,
    unfoldSymbolEq_7 D δ q b U, unfoldSymbolEq_7 D δ q W b,
    unfoldSymbolEq_7 D δ q (1 + b) U, unfoldSymbolEq_7 D δ q (1 + b) b]
  clear_value b U W
  generalize natDegreeIdentity D δ q (U * W) (b * W) = f1
  generalize natDegreeIdentity D δ q U (b * W) = f2
  generalize natDegreeIdentity D δ q W (b * W) = f3Impl
  generalize natDegreeIdentity D δ q U b = f4
  generalize natDegreeIdentity D δ q W U = f5
  generalize natDegreeIdentity D δ q b W = pairIdentity_2
  generalize natDegreeIdentity D δ q W W = valueEqZero_24
  generalize natDegreeIdentity D δ q U (1 + b) = subgroupRelFderivIdentity
  generalize natDegreeIdentity D δ q (-1) U = subgroupRelFderivIdentity_2
  generalize natDegreeIdentity D δ q b (1 + b) = mulOneMonomialIdentityGt
  generalize natDegreeIdentity D δ q (-1) b = hPowEqLeTrans_20
  generalize natDegreeIdentity D δ q b b = hAddEqValuation_2
  generalize subringIdentity D U = sqrtInProof
  generalize subringIdentity D b = rangeLeStar
  subst hW
  field_simp
  ring

theorem powBoundInProof_1586 {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem maxLeM_3 (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem sizeLeM {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * jjImpl D δ g h) ≤ M) (h2 : w (b * subringIdentity D g) ≤ M) (h3 : w (b * subringIdentity D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact maxLeM_3 _ _ _ _ h1 (maxLeM_3 _ _ _ _ h2 h3)

theorem powLeT_4 {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 e3Impl e4 e5 e6 e7Impl e8 : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * e3Impl) ≤ T)
    (h4 : w (b ^ 2 * e4) ≤ T) (h5 : w (b ^ 2 * e5) ≤ T) (h6Impl : w (b ^ 2 * e6) ≤ T)
    (h7 : w (b ^ 2 * e7Impl) ≤ T) (h8Impl : w (b ^ 2 * e8) ≤ T) :
    w (b ^ 2 * (e1 + e2 + e3Impl + e4 - e5 + e6 - e7Impl + e8)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + e3Impl + e4 - e5 + e6 - e7Impl + e8) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * e3Impl + b ^ 2 * e4 - b ^ 2 * e5 + b ^ 2 * e6 - b ^ 2 * e7Impl + b ^ 2 * e8 by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) h6Impl) h7) h8Impl

theorem valGtPow_2 : AlgImpl → Val fun D u w δ q => CondSuccCondition D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((natDegreeIdentity D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - natDegreeIdentity D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - natDegreeIdentity D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (natDegreeIdentity D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - natDegreeIdentity D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2)) +
      (natDegreeIdentity D δ q (u 3 / u 2) (u 3 / u 2) - subringIdentity D (u 3 / u 2) ^ 2) -
      (natDegreeIdentity D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - natDegreeIdentity D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - natDegreeIdentity D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (natDegreeIdentity D δ q (-1) (-u 1 / u 3) - subringIdentity D (-u 1 / u 3) ^ 2) -
      (natDegreeIdentity D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - natDegreeIdentity D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - natDegreeIdentity D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (natDegreeIdentity D δ q (-1) ((u 0 + u 1) / u 3) - subringIdentity D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u aevalElim_16 w δ q hw2Impl hap isIntegralInProof_184 valuationAlgebraMap_5
  obtain ⟨-, hB2, frameInProof_3, frameInProof_8, hMap_12, -, sumFinsuppEquivProdFinsuppInProof_2, sumFinsuppEquivProdFinsuppInProof_3, -, hMulZeroDistinct_2, -⟩ :=
    valEqSubringIdentity K F D u aevalElim_16 w δ q hw2Impl hap isIntegralInProof_184 valuationAlgebraMap_5
  obtain ⟨hcomapImpl, submoduleMatrix_8, hC3, submoduleMatrix_21, submoduleMatrix_28, toAffineInProof_5, hHcomm⟩ :=
    valGtSubringIdentity_5 K F D u aevalElim_16 w δ q hw2Impl hap isIntegralInProof_184 valuationAlgebraMap_5
  have hL := hAlg.2.1 K F D u aevalElim_16 w δ q hw2Impl hap isIntegralInProof_184
  have h3 : u 3 ≠ 0 := aevalElim_16.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (aevalElim_16.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at hB2; exact zero_ne_one hB2
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (aevalElim_16.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (aevalElim_16.ne 2)
  have hbW := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with hM
  have hjW : w ((u 0 + u 1) / u 3 * jjImpl D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [jjImpl, symbol]
  have hS := sizeLeM D w δ ((u 0 + u 1) / u 3)
  have hX := maxLeM_3 (w ((u 0 + u 1) / u 3))
  have hT := powBoundInProof_1586 w ((u 0 + u 1) / u 3)
  apply powLeT_4
  · exact hT _ _ _ (hL _ _ _ hU hbW hW).1
      (hX _ _ _ (hS _ _ _ toAffineInProof_5 frameInProof_3 submoduleMatrix_8) (hS _ _ _ hHcomm hcomapImpl submoduleMatrix_8))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ sumFinsuppEquivProdFinsuppInProof_2 frameInProof_8 frameInProof_3) (hS _ _ _ hC3 hcomapImpl frameInProof_3))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ submoduleMatrix_28 frameInProof_8 hcomapImpl) (hS _ _ _ hjW hcomapImpl hcomapImpl))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact hcomapImpl)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ sumFinsuppEquivProdFinsuppInProof_3 hMap_12 frameInProof_3) (hS _ _ _ hC3 hcomapImpl frameInProof_3))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact frameInProof_3)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ hMulZeroDistinct_2 hMap_12 frameInProof_8) (hS _ _ _ submoduleMatrix_21 hcomapImpl frameInProof_8))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact frameInProof_8)

theorem powBoundInProof_1581 {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem powBoundInProof_1571 {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem valGtSubringIdentity_4 : AlgImpl → Val fun D u w δ q => CondSuccCondition D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * natDegreeIdentity D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * subringIdentity D (-u 1 / u 3) * (subringIdentity D ((u 0 + u 1) / u 3) - subringIdentity D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * natDegreeIdentity D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * natDegreeIdentity D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * subringIdentity D ((u 0 + u 1) / u 3) * (subringIdentity D ((u 0 + u 1) / u 3) - subringIdentity D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (natDegreeIdentity D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - subringIdentity D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have logHeightInProof_12 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, hbbImpl, -, -, -, -, hjU, -, hjb⟩ :=
    valEqSubringIdentity K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with hBEqMatrix
  set U := -u 1 / u 3 with hUdef
  set M := max (w (b * jjImpl D δ (u 1 / u 3) b)) (max (w (b * subringIdentity D (u 1 / u 3)))
    (w (subringIdentity D (u 2 / u 3)))) with hMdefImpl
  by_cases hb0Impl : b = 0
  · rw [hb0Impl]; simp
  have hU0Impl : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hMulEqLeMulOfOneLeLeft_4 : w b ≤ 1 := le_of_lt hb1
  have hi := (logHeightInProof_12 U b U hU0Impl hb0Impl hU0Impl).2.2.2 hMulEqLeMulOfOneLeLeft_4 hb2
  have hj := (logHeightInProof_12 b b b hb0Impl hb0Impl hb0Impl).2.2.2 hMulEqLeMulOfOneLeLeft_4 hb2
  have hk := (logHeightInProof_12 b b b hb0Impl hb0Impl hb0Impl).2.2.1
  have e1 := powBoundInProof_1581 w b _ _ _ M hi hjU hU
  have e2 := powBoundInProof_1581 w b _ _ _ M hj hjb hbbImpl
  have e3Impl := powBoundInProof_1571 w b _ _ M hMulEqLeMulOfOneLeLeft_4 hk hbbImpl
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) e3Impl

theorem powLeOne_23 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem powLeOne_22 {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem sqrtLeMax_2 {F : Type} [Field F] (w : Valuation F Γ)
    (b sqrtInProof rangeLeStar j realInProof_82 AlgebraicNumbersImpl P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * sqrtInProof) ≤ M) (hobImpl : w (b * rangeLeStar) ≤ M) (hj : w (b * j) ≤ M)
    (mvPowerSeriesPderiv_2 : w realInProof_82 ≤ 1) (hQb : w AlgebraicNumbersImpl ≤ 1) (hP : b * (sqrtInProof - rangeLeStar) = -P) (hA : w (P * sqrtInProof) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * sqrtInProof * (sqrtInProof - rangeLeStar) +
      b ^ 2 * (1 + b) ^ 2 * rangeLeStar ^ 2 + b ^ 3 * (j ^ 2 + realInProof_82 * rangeLeStar ^ 2 + AlgebraicNumbersImpl * sqrtInProof ^ 2 + sqrtInProof * rangeLeStar)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * sqrtInProof * (sqrtInProof - rangeLeStar) +
      b ^ 2 * (1 + b) ^ 2 * rangeLeStar ^ 2 + b ^ 3 * (j ^ 2 + realInProof_82 * rangeLeStar ^ 2 + AlgebraicNumbersImpl * sqrtInProof ^ 2 + sqrtInProof * rangeLeStar) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * sqrtInProof)) + ((1 + b) ^ 2 * (b * rangeLeStar) ^ 2 +
        (b * (b * j) ^ 2 + b * realInProof_82 * (b * rangeLeStar) ^ 2 + b * AlgebraicNumbersImpl * (b * sqrtInProof) ^ 2 +
          b * (b * sqrtInProof) * (b * rangeLeStar))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * sqrtInProof) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have hbMImpl : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have hQdisj : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine hbMImpl _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * sqrtInProof * (sqrtInProof - rangeLeStar) +
      b ^ 2 * (1 + b) ^ 2 * rangeLeStar ^ 2 + b ^ 3 * (j ^ 2 + realInProof_82 * rangeLeStar ^ 2 + AlgebraicNumbersImpl * sqrtInProof ^ 2 + sqrtInProof * rangeLeStar)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (powLeOne_23 w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ hobImpl
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact hbMImpl _ (hsq _ hj)
        · exact hQdisj realInProof_82 _ mvPowerSeriesPderiv_2 hobImpl
        · exact hQdisj AlgebraicNumbersImpl _ hQb hU
        · rw [mul_assoc]; exact hbMImpl _ (hM2 _ _ hU hobImpl)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem valGtSubringIdentity_3 : Val fun D u w δ q => CondSuccCondition D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * subringIdentity D (-u 1 / u 3) * (subringIdentity D (-u 1 / u 3) - subringIdentity D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * subringIdentity D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * natDegreeIdentity D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, hOfMulPow_7, hbUImpl, hbbImpl, -, hjU, -⟩ := valEqSubringIdentity K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have h01Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hU0Impl : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have hb0Impl : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero h01Impl h3
  have hP : (u 0 + u 1) / u 3 * (subringIdentity D (-u 1 / u 3) - subringIdentity D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * subringIdentity D (u 0 / u 1)) := by
    unfold subringIdentity
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * subringIdentity D (u 0 / u 1) * subringIdentity D (-u 1 / u 3)) =
      w (u 0 / u 3 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1)) := by
    have hOU : subringIdentity D (-u 1 / u 3) = subringIdentity D (u 1 / u 3) := by
      unfold subringIdentity; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [hOU, mul_right_comm]
  unfold natDegreeIdentity
  exact sqrtLeMax_2 w _ _ _ _ _ _ _ _ _ hb1.le hOfMulPow_7 hbUImpl hbbImpl hjU
    (powLeOne_22 w q _ hfr.bound hU0Impl) (powLeOne_22 w q _ hfr.bound hb0Impl) hP hA

theorem subringIdentityIdentity_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) :
    (u 0 + u 1) * subringIdentity D (u 1 / u 3) = -(u 0 * subringIdentity D (u 0 / u 1) + u 2 * subringIdentity D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * subringIdentity D (u 1 / u 3) + (u 0 * subringIdentity D (u 0 / u 1) + u 2 * subringIdentity D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold Arithmetic.LevelSeven.subringIdentity
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem mulIdentity_1449 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem subringIdentityIdentity_133 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : maxCoordinateValuation w u = w (u k)) :
    pp D w u i j = w (u i * u j * subringIdentity D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold Arithmetic.LevelSeven.pp
  rw [hk, map_div₀, map_pow]

theorem valGtSubringIdentity_7 : Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (u 0 / u 3 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, coeffInProof_53⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hNeInProof : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have h01Impl : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have hAddEqValuation_8 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, hAddEqValuation_8, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have hMapDivIdentity_2 : w (u 1 / u 0) = 1 := by rw [map_div₀, h01Impl, div_self (hNeInProof 1)]
  have hValuationSubringEqMul_2 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (hNeInProof 3)]
  have hnA : maxCoordinateValuation w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [h01Impl, h23]
    · exact max_le (unfoldLeSupLe w u 1) (unfoldLeSupLe w u 3)
  have hep : ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hz1Impl : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 ≤ maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 ≤
      maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : isUnitIffEval w u (u 0 / u 3 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1) / u 0) =
      w ((u 0 * subringIdentity D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold Arithmetic.LevelSeven.isUnitIffEval
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with hagImpl | hga
  · have hk : maxCoordinateValuation w u = w (u 3) := by rw [hnA, max_eq_right hagImpl]
    refine le_trans (pow_le_pow_left'      ?_ 7) hz1Impl
    calc w ((u 0 * subringIdentity D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [mulIdentity_1449 w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, hValuationSubringEqMul_2, one_pow]),
            subringIdentityIdentity_133 D w u 1                3 3 hk, subringIdentityIdentity_133 D w u 0 1 3 hk, ← map_mul]
      _ ≤ maxWronskianRatio D w u * pairedWronskianRatio D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : maxCoordinateValuation w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have hscImpl : smallerPairValuationRatio w u = w (u 3 / u 1) := by
      unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
      rw [h01Impl, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have hidImpl := subringIdentityIdentity_116 D u            hu
    rcases le_or_gt (w (u 0 * subringIdentity D (u 0 / u 1))) (w (u 2 * subringIdentity D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) hz1Impl
      have finsuppSingle_53 : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (hNeInProof 1))).2 hga.le
      calc w ((u 0 * subringIdentity D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * subringIdentity D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * subringIdentity D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * subringIdentity D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     subringIdentity D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [mulIdentity_1449 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, hMapDivIdentity_2, hValuationSubringEqMul_2, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' finsuppSingle_53
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [subringIdentityIdentity_133 D w                u 1 3 1 hk, subringIdentityIdentity_133 D w u 2 3 1 hk, ← map_mul]
        _ ≤ maxWronskianRatio D w u * pairedWronskianRatio D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have hOL : w ((u 0 + u 1) * subringIdentity D (u 1 / u 3)) = w (u 0 * subringIdentity D (u 0 / u 1)) := by
        rw [hidImpl, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * subringIdentity D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * subringIdentity D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * subringIdentity D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, hOL]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * pp D w u 1 3 ^ 2 / smallerPairValuationRatio w u ^ 5 := by
            rw [mulIdentity_1449 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, hMapDivIdentity_2, hValuationSubringEqMul_2, one_pow, one_pow, one_mul]),
              subringIdentityIdentity_133 D w u                1 3 1 hk, hscImpl, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem valGtPow_3 : Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have h01Impl : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : maxNonnegative D w δ u ^ 14 ≤ maxNonnegative_2 D w δ u := by
    unfold maxNonnegative_2
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [maxNonnegative, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * nonnegativeMaxNonnegative D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold nonnegativeMaxNonnegative
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have h6Impl : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← h01Impl, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold isUnitIffEval
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, h6Impl, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ maxCoordinateValuation w u ^ 6 := pow_le_pow_left' (unfoldLeSupLe w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (nonnegativeMaxNonnegative D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (nonnegativeMaxNonnegative D δ u) ^ 14 * maxCoordinateValuation w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (nonnegativeMaxNonnegative D δ u) ^ 7 * maxCoordinateValuation w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem maxLePow_32 (a c e : Γ) (hSingleIdentityDivisibility : e ≤ a) (qIdentity : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left hSingleIdentityDivisibility _).trans (mul_le_mul_right (pow_le_pow_left' qIdentity 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' qIdentity 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powLeMax_44 (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (hSingleIdentityDivisibility : e ≤ a)
    (qIdentity : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (maxLePow_32 a c e hSingleIdentityDivisibility qIdentity) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valGtSubringIdentity_6 : Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3)) ^ 2 / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, h01Impl, hAddNeZero_2⟩ := hN
  have hs2Impl : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hPermIdentity : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w h01Impl]
  have epsInProof_12 : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [hs2Impl, Valuation.map_neg]; exact hAddNeZero_2)]
  have hnA : Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u = max (w (u 1)) (w (u 3)) := by
    unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hPermIdentity, epsInProof_12]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have hscImpl : Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio w u = min (w (u 1)) (w (u 3)) / Arithmetic.FourTermSeventhPowers.maxCoordinateValuation w u := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hPermIdentity, epsInProof_12, max_self, max_self]
  have hep : Arithmetic.LevelSeven.pp D w u 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold Arithmetic.LevelSeven.pp at hep
  unfold isUnitIffEval Arithmetic.LevelSeven.maxNonnegative_2
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have valuationEp : w (u 1) * w (u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [hscImpl, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (subringIdentity D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, hPermIdentity, epsInProof_12]
    _ ≤ _ := powLeMax_44 _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        h01Impl.le hAddNeZero_2.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using valuationEp) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem maxIdentity_201 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h10Impl : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    maxCoordinateValuation w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold maxCoordinateValuation
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [h10Impl, h23]
  · unfold maxCoordinateValuation
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem subringIdentityIdentity_186 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * subringIdentity D (u 2 / u 3) = (u 0 + u 1) * subringIdentity D (u 1 / u 3) + u 0 * subringIdentity D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold subringIdentity
  rw [hD]
  field_simp
  ring

theorem valGtSubringIdentity_2 : Val fun D u w δ _ => CondSuccCondition D w u →
    isUnitIffEval w u (subringIdentity D (u 2 / u 3) ^ 2 / u 0) ≤ maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, coeffInProof_53⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hNeInProof := hu.ne
  have h10Impl : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have hwne : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hNeInProof i)
  have hA := maxIdentity_201 w u h10Impl h23
  have hz1Impl : (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 ≤ maxNonnegative_2 D w δ u := by
    unfold maxNonnegative_2
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold isUnitIffEval
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : maxCoordinateValuation w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (subringIdentity D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [hNeInProof 0]
    have hp : w (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, h10Impl, div_self (hwne 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) hz1Impl
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : maxCoordinateValuation w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : subringIdentity D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have hidImpl := subringIdentityIdentity_186 D u hs          (hNeInProof 0) (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
    have hbdImpl : w (u 2 * subringIdentity D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * subringIdentity D (u 1 / u 3))) (w (u 0 * subringIdentity D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   hidImpl]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * subringIdentity D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (hNeInProof 2) ho)
    have injectivePos_2 : 0 < w (u 2 * subringIdentity D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (hwne 3)]
    have hPowIdentity_11 : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (hwne 3))
    rcases le_max_iff.1 hbdImpl with hc | hc
    · have hL : subringIdentity D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have h01Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (subringIdentity D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * subringIdentity D (u 2 / u 3) / ((u 0 + u 1) * subringIdentity D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 2, hNeInProof 3]
      have analyticAtEqDet : w (u 2 * subringIdentity D (u 2 / u 3) / ((u 0 + u 1) * subringIdentity D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  injectivePos_2 hc)).2 hc
      have wbImpl : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ hPowIdentity_11).2 coeffInProof_53.le
      have mvPolynomialAddBound : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (hwne 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [h10Impl, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * subringIdentity D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have hscImpl : smallerPairValuationRatio w u = w (u 0) / w (u 3) := by
        unfold smallerPairValuationRatio
        rw [h10Impl, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have ht1Impl : ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 ≤
          maxNonnegative_2 D w δ u := by
        unfold maxNonnegative_2
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) ht1Impl
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, hscImpl]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' analyticAtEqDet 14))
        (pow_le_one' wbImpl 6)) mvPolynomialAddBound) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : subringIdentity D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (subringIdentity D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * subringIdentity D (u 2 / u 3) / (u 0 * subringIdentity D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 2, hNeInProof 3]
      have analyticAtEqDet : w (u 2 * subringIdentity D (u 2 / u 3) / (u 0 * subringIdentity D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  injectivePos_2 hc)).2 hc
      have hValuationDistinct_21 : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, h10Impl]
        exact (div_le_one₀ hPowIdentity_11).2 hlt.le
      have hPowBound_93 : w (u 2 * u 3 * subringIdentity D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have hPowBound_94 : w (u 0 * u 1 * subringIdentity D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) hz1Impl
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hPowBound_93, hPowBound_94]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' analyticAtEqDet 7)) hValuationDistinct_21) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end valGtGam

theorem valGtGam_2 : AlgImpl → Val fun D u w δ q => CondSuccCondition D w u →
    w (gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [valGtGam.gamEqPow_2 K F D u hu δ q]
  have hE := valGtGam.valGtPow_2 hA K F D u hu w δ q h2 hap hfr hN
  have hF := valGtGam.valGtSubringIdentity_4 hA K F D u hu w δ q h2 hap hfr hN
  have hG := valGtGam.valGtSubringIdentity_3 K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem valGtGam : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => CondSuccCondition D w u →
    isUnitIffEval w u (gam_3 D δ q u / u 0 - gam_3 D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * maxNonnegative_2 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := valGtGam_2 hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      isUnitIffEval w u (m / u 0) ≤ maxNonnegative_2 D w δ u →
      isUnitIffEval w u ((gam_3 D δ q u - gam_3 D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * maxNonnegative_2 D w δ u :=
    fun m h1 h3 => (powBoundInProof_1647 w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * subringIdentity D (u 1 / u 3) * subringIdentity D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (valGtGam.valGtSubringIdentity_7 K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (valGtGam.valGtPow_3 K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (valGtGam.valGtSubringIdentity_6 K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (valGtGam.valGtSubringIdentity_2 K F D u hu w δ q h2 hap hfr hN)

theorem valueEqZero_1153 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem mulOneOneMulLe_9 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [valueEqZero_1153 hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem valueNeZero_493 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem subringIdentityIdentity_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityEqZero_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : subringIdentity D 1 = 0 := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.map_one_eq_zero, zero_div]

theorem subringIdentityIdentity_223 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : subringIdentity D (1 / g) = -subringIdentity D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem unfoldArithmeticEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ h g = -jjImpl D δ g h := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring

theorem valueEqZero_1035 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  simp

theorem unfoldArithmeticEq_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  rw [unfoldArithmeticEq_4 D δ g h]
  ring

theorem mulLeY {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem subringIdentityBound_33 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (ofMulPow_2 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (jjImpl D δ c h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ c h = δ c * subringIdentity D h / c / 2 := by
    unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol Arithmetic.LevelSeven.subringIdentity
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact mulLeY one_ne_zero ((Valuation.ne_zero_iff w).2 ofMulPow_2) (by rwa [mul_one])

theorem mulLeSubringIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ofMulPow_2 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  have e : jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * subringIdentity D h / (g * g') / 2 := by
    unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol Arithmetic.LevelSeven.subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact mulLeY ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 ofMulPow_2) (by rw [map_mul]; exact hap.mul g g')

theorem tBound_18 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem tBound_21 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem sizeBound_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : BoundMaxOfFnData w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (subringIdentity D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (subringIdentity D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem sizeLeT {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (jjImpl D δ g h) ≤ T) (hg : w (subringIdentity D g) ≤ T) (hh : w (subringIdentity D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem subLeMax_19 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hL : ModelCondition)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (natDegreeIdentity D δ q (-a / b) (-1 / b) - natDegreeIdentity D δ q (-a) (-b)) ≤
      w 2 * max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have ofMulPow_2 : (2 : F) ≠ 0 := valueNeZero_493 (K := K)
  have hTj : w (jjImpl D δ a b) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) :=
    le_max_left _ _
  have hEqInProof_37 : w (subringIdentity D a) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hEqInProof_35 : w (subringIdentity D b) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) = T at hTj hEqInProof_37 hEqInProof_35 ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have hZImpl : -1 / b ≠ 0 := div_ne_zero hm hb
  have hZModDistinct : -(-1 / b) ≠ 0 := neg_ne_zero.2 hZImpl
  have hz : ∀ x : F, subringIdentity D x = 0 → w (subringIdentity D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have smulVecMul : w (subringIdentity D (-a)) ≤ T := by rw [subringIdentityIdentity_93]; exact hEqInProof_37
  have isOpenInProof_35 : w (subringIdentity D (-b)) ≤ T := by rw [subringIdentityIdentity_93]; exact hEqInProof_35
  have hImageMonoIdentity_2 : w (subringIdentity D (-1 / b)) ≤ T := by
    rw [neg_div, subringIdentityIdentity_93, subringIdentityIdentity_223 D b hb, Valuation.map_neg]
    exact hEqInProof_35
  have hInfLeRightIdentity : w (subringIdentity D (-(-1 / b))) ≤ T := by rw [subringIdentityIdentity_93]; exact hImageMonoIdentity_2
  have oneMemPow : subringIdentity D 1 = 0 := subringIdentityEqZero_8 D
  have hSubmoduleIdentity : subringIdentity D (-1) = 0 := by rw [subringIdentityIdentity_93]; exact oneMemPow
  obtain ⟨d1, matrixInProof_243⟩ := mulOneOneMulLe_9 hap
  have matrixBound_22 : ∀ x, w (jjImpl D δ 1 x) ≤ w (subringIdentity D x) := fun x =>
    subringIdentityBound_33 D w δ ofMulPow_2 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have hSubringIdentityIdentity_58 : ∀ x, w (jjImpl D δ (-1) x) ≤ w (subringIdentity D x) := fun x =>
    subringIdentityBound_33 D w δ ofMulPow_2 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) matrixInProof_243
  have hByIdentity_725 : w (jjImpl D δ (-b) a) ≤ T := by
    have e := mulLeSubringIdentity_4 D w δ hap ofMulPow_2 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine tBound_18 w (le_trans e hEqInProof_37) (le_trans (hSubringIdentityIdentity_58 a) hEqInProof_37) ?_
    rw [unfoldArithmeticEq_4, Valuation.map_neg]
    exact hTj
  have hByIdentity_790 : w (jjImpl D δ (-a) (-b)) ≤ T := by
    have e := mulLeSubringIdentity_4 D w δ hap ofMulPow_2 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine tBound_18 w (le_trans e isOpenInProof_35) (le_trans (hSubringIdentityIdentity_58 (-b)) isOpenInProof_35) ?_
    rw [unfoldArithmeticEq_4, Valuation.map_neg]
    exact hByIdentity_725
  have hByIdentity_764 : w (jjImpl D δ (-b) (-a)) ≤ T := by
    rw [unfoldArithmeticEq_4, Valuation.map_neg]
    exact hByIdentity_790
  have hByIdentity_791 : w (jjImpl D δ (-1 / b) (-a)) ≤ T := by
    have e := mulLeSubringIdentity_4 D w δ hap ofMulPow_2 (-b) (-1 / b) (-a) hB hZImpl hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact tBound_21 w (le_trans e smulVecMul) (le_trans (matrixBound_22 (-a)) smulVecMul) hByIdentity_764
  have hByIdentity_574 : w (jjImpl D δ (-a) (-1 / b)) ≤ T := by
    rw [unfoldArithmeticEq_4, Valuation.map_neg]
    exact hByIdentity_791
  have hByIdentity_415 : w (jjImpl D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [valueEqZero_1035, map_zero]
    exact zero_le
  have hByIdentity_562 : w (jjImpl D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := mulLeSubringIdentity_4 D w δ hap ofMulPow_2 (-1) (-1 / b) (-1 / b) hm hZImpl hZImpl
    rw [neg_one_mul] at e
    exact tBound_18 w (le_trans e hImageMonoIdentity_2) (le_trans (hSubringIdentityIdentity_58 _) hImageMonoIdentity_2) hByIdentity_415
  have s1 := sizeLeT D w δ hByIdentity_574 smulVecMul hImageMonoIdentity_2
  have s2 := sizeLeT D w δ hByIdentity_562 hInfLeRightIdentity hImageMonoIdentity_2
  have s3Impl := sizeLeT D w δ (le_trans (hSubringIdentityIdentity_58 _) hImageMonoIdentity_2) (hz _ hSubmoduleIdentity) hImageMonoIdentity_2
  have s4Impl := sizeLeT D w δ hByIdentity_415 hImageMonoIdentity_2 hImageMonoIdentity_2
  have cardGt := sizeLeT D w δ hByIdentity_764 isOpenInProof_35 smulVecMul
  have synthInstanceCheckSynthOrder := sizeLeT D w δ hByIdentity_791 hImageMonoIdentity_2 smulVecMul
  have valuationSubringMembership := sizeLeT D w δ (le_trans (matrixBound_22 _) smulVecMul) (hz _ oneMemPow) smulVecMul
  have hLamIdentity_5 := sizeLeT D w δ hByIdentity_790 smulVecMul isOpenInProof_35
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (subringIdentity D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' hImageMonoIdentity_2 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA hZImpl hZModDistinct).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm hZImpl hZImpl).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have hMaxEqBy_6 := (hL' 1 (-1 / b) 1 h1 hZImpl h1).2
  have e5 := (hL' (-b) (-a) (-1 / b) hB hA hZImpl).1
  rw [show -b * (-1 / b) = 1 by field_simp] at e5
  have e6 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at e6
  have key : natDegreeIdentity D δ q (-a / b) (-1 / b) - natDegreeIdentity D δ q (-a) (-b) =
      (natDegreeIdentity D δ q (-a / b) (-1 / b) - natDegreeIdentity D δ q (-a) (-1 / b) -
        natDegreeIdentity D δ q (-(-1 / b)) (-1 / b)) +
      (natDegreeIdentity D δ q (-(-1 / b)) (-1 / b) - natDegreeIdentity D δ q (-1) (-1 / b) -
        natDegreeIdentity D δ q (-1 / b) (-1 / b)) +
      (natDegreeIdentity D δ q (-1) (-1 / b) - subringIdentity D (-1 / b) ^ 2) +
      (natDegreeIdentity D δ q (-1 / b) (-1 / b) - subringIdentity D (-1 / b) ^ 2) + 2 * subringIdentity D (-1 / b) ^ 2 -
      (natDegreeIdentity D δ q 1 (-a) - natDegreeIdentity D δ q (-b) (-a) - natDegreeIdentity D δ q (-1 / b) (-a)) -
      (natDegreeIdentity D δ q 1 (-a) - natDegreeIdentity D δ q 1 (-a) - natDegreeIdentity D δ q 1 (-a)) -
      2 * natDegreeIdentity D δ q (-a) (-b) := by
    rw [unfoldArithmeticEq_13 D δ q (-b) (-a), unfoldArithmeticEq_13 D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR s3Impl s4Impl)
  · exact le_trans hMaxEqBy_6.1 hO
  · exact le_trans hMaxEqBy_6.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans e5 (hR cardGt synthInstanceCheckSynthOrder)
  · exact le_trans e6 (hR valuationSubringMembership valuationSubringMembership)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (sizeBound_50 D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' hLamIdentity_5 2)) _

theorem swapIdentity_8 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem subLeMax_20 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) (hL : ModelCondition)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (prodMemF D δ q u - prodMemF D δ q (u ∘ σ)) ≤ w 2 * max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have n2Impl := hu.ne 2
  have toNNRealSubmodule := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 toNNRealSubmodule
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero n2Impl toNNRealSubmodule
  have submonoidInProof := subLeMax_19 D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := subLeMax_19 D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [unfoldArithmeticEq_4, Valuation.map_neg, max_comm (w (subringIdentity D (u 2 / u 3))),
    unfoldArithmeticEq_13 D δ q (-(u 2 / u 3))] at G2
  have h0 : prodMemF D δ q u = natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : prodMemF D δ q (u ∘ σ) = natDegreeIdentity D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : natDegreeIdentity D δ q (-u 1 / u 2) (-u 3 / u 2) =
      natDegreeIdentity D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : natDegreeIdentity D δ q (-u 2 / u 1) (-u 3 / u 1) =
      natDegreeIdentity D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases swapIdentity_8 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, unfoldArithmeticEq_13 D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact submonoidInProof
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, unfoldArithmeticEq_13 D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      unfoldArithmeticEq_13 D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact submonoidInProof

theorem swapIdentity_5 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem unfoldArithmeticEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    subringIdentityIdentity_223 D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem nonnegativeIdentity_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w (toFunInvFun j u) := by
  obtain ⟨j, h1, h23⟩ := swapIdentity_5 τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [unfoldArithmeticEq, unfoldArithmeticEq, unfoldArithmeticEq, unfoldArithmeticEq, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, unfoldArithmeticEq_9 D w u hu (swap 1 j.succ 3)]

theorem notUIdentitySwap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ CondSuccCondition D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := uIdentity_46 D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := nonnegativeIdentity_19 D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← leAntisymmUnfoldEq_3 D w u σ]
  exact hi

theorem powBoundInProof_977 {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (hvImpl : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz hvImpl)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem maxBound_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : maxCoordinateValuation w u ≠ 0) :
    max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (maxWronskianRatio D w u)
        (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) * maxCoordinateValuation w u ^ 4 := by
  have inlInr : 0 < maxCoordinateValuation w u := zero_lt_iff.2 hN
  generalize hM : max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : matrixIdentityEqToP D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have mulEqAdd : w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * maxCoordinateValuation w u ^ 4 := by
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP at hjk
    rw [div_le_iff₀ (pow_pos inlInr 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have hFinrankIdentity_10 : w (subringIdentity D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * maxCoordinateValuation w u ^ 4 := by
    have h := hpp 1 3
    unfold Arithmetic.LevelSeven.pp at h
    rw [div_le_iff₀ (pow_pos inlInr 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact powBoundInProof_977 h (unfoldLeSupLe w u 0) (unfoldLeSupLe w u 2)
  have hIsAlgebraicIdentity_3 : w (subringIdentity D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * maxCoordinateValuation w u ^ 4 := by
    have h := hpp 2 3
    unfold Arithmetic.LevelSeven.pp at h
    rw [div_le_iff₀ (pow_pos inlInr 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact powBoundInProof_977 h (unfoldLeSupLe w u 0) (unfoldLeSupLe w u 1)
  rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact mulEqAdd
  · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hFinrankIdentity_10
    · exact hIsAlgebraicIdentity_3

theorem powBoundInProof_1054 {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have inlInr : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ inlInr, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos inlInr 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem subLeMax_21 : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) = maxCoordinateValuation w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hEImpl
  have hE0 : E = prodMemF D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (uIdentity_46 D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hAlgebraMapNeRatFunc : E' = prodMemF D δ q (u ∘ σ) / u 0 := by
    rcases hEImpl with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (notUIdentitySwap D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, leAntisymmUnfoldEq_2, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst hE0 hAlgebraMapNeRatFunc
  rw [← sub_div]
  have hN : maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := subLeMax_20 D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := maxBound_115 D w δ u hN
  unfold Arithmetic.LevelSeven.isUnitIffEval
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact powBoundInProof_1054 hN hd hk

theorem equivIdentity_24 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem equivDistinct : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem subringIdentityIdentity_219 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D g⁻¹ = - subringIdentity D g := by
  unfold Arithmetic.LevelSeven.subringIdentity
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem arithmeticIdentity_52 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    Arithmetic.LevelSeven.pp D w u i j = Arithmetic.LevelSeven.pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, subringIdentityIdentity_219, mul_comm (u j) (u i)]
  congr 1
  rw [show (-subringIdentity D (u i / u j)) ^ 7 = -(subringIdentity D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem arithmeticEqMax {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) =
      max (Arithmetic.LevelSeven.pp D w u (σ 0) (σ 1)) (Arithmetic.LevelSeven.pp D w u (σ 2) (σ 3)) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  rw [unfoldArithmeticEq, unfoldArithmeticEq]

theorem notEquivIdentityArithmetic {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ CondSuccCondition D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := equivIdentity_24 σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [leAntisymmUnfoldEq_3, arithmeticEqMax] at hl
  have e : Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun i u) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ σ) := by
    unfold toFunInvFun
    rw [arithmeticEqMax, arithmeticEqMax]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, arithmeticIdentity_52 D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, arithmeticEqMax]
  exact hl

theorem equivIdentity_57 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) (h0 : w (u 0) < maxCoordinateValuation w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : GamEquivCondition D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = maxCoordinateValuation w u ∧ w (u (σ 3)) = maxCoordinateValuation w u ∧
      E = (u ∘ σ) 0 * prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (notEquivIdentityArithmetic D w u hz σ hσ)
  · rw [leAntisymmUnfoldEq_2] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [leAntisymmUnfoldEq_2] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem equivIdentity_39 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) (h0 : w (u 0) < maxCoordinateValuation w u) (E : F) (hE : GamEquivCondition D w δ q u E) :
    w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u ∧
      E = u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2 :=
  equivIdentity_57 D w δ q u hz h0 1 rfl E hE

theorem subLeMax_9
    (ha : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
      w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
      isUnitIffEval w u ((u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + subringIdentity D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            gam D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
      w (u 1) = maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      isUnitIffEval w u ((u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) -
        ((u ∘ σ) 0 * prodMemF D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3) * gam D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2 ^ 49 *
        max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hEImpl
  obtain ⟨h2u, hPowEqBy_76, rfl⟩ := equivIdentity_39 D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := equivIdentity_57 D w δ q u hz h0 σ hσ E' hEImpl
  by_cases h1 : w (u 1) = maxCoordinateValuation w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u hPowEqBy_76 σ hσ
  · have n2Impl : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have toNNRealSubmodule : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases equivDistinct σ hσ n2Impl toNNRealSubmodule with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, integralIdentityEq]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u hPowEqBy_76

def equivSwap_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * prodMemF D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + subringIdentity D (v 1 / v 3) * gam D v / v 2

def maxUniv_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
    (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (jjImpl D δ (u 0 / u 3) (u 2 / u 3))) (w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)))))

namespace subLeMax_33

theorem mulLeSubringIdentity_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (subringIdentity D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * subringIdentity D k := by
    unfold subringIdentity; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (subringIdentity D k) ≤ w 2 * w c * w (subringIdentity D k) := mul_le_mul_left hE _
    _ = w (subringIdentity D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem subringIdentityIdentity_122 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ (g * g') k - jjImpl D δ g k - jjImpl D δ g' k) ≤ w (subringIdentity D k) ∧
      w (jjImpl D δ (-1) k) ≤ w (subringIdentity D k) ∧ w (jjImpl D δ 1 k) ≤ w (subringIdentity D k) ∧
      jjImpl D δ g k = -jjImpl D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, jjImpl D δ a b = 0 := fun a b => by simp [jjImpl, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : jjImpl D δ (g * g') k - jjImpl D δ g k - jjImpl D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold jjImpl symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine mulLeSubringIdentity_7 D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : jjImpl D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold jjImpl symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine mulLeSubringIdentity_7 D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : jjImpl D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold jjImpl symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine mulLeSubringIdentity_7 D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold jjImpl symbol
    ring

theorem mulLePow_126 {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem powBoundInProof_1255 {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact mulLePow_126 ha ha

theorem powBoundInProof_1574 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : BoundMaxOfFnData w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (jjImpl D δ x k) ≤ B) (subringIdentity_59 : w (subringIdentity D x) ≤ B)
    (hok : w (subringIdentity D k) ≤ B) : w (natDegreeIdentity D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact powBoundInProof_1255 hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (powBoundInProof_1255 hok)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (powBoundInProof_1255 subringIdentity_59)
  · rw [map_mul]; exact mulLePow_126 subringIdentity_59 hok

theorem subringIdentityIdentity_162 : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (subringIdentity D g) ≤ B → w (subringIdentity D k) ≤ B → w (jjImpl D δ g k) ≤ B → w (jjImpl D δ g⁻¹ k) ≤ B →
    w (jjImpl D δ 1 k) ≤ B → w (jjImpl D δ (-1) k) ≤ B →
    natDegreeIdentity D δ q g k = natDegreeIdentity D δ q k g ∧ w (natDegreeIdentity D δ q g k) ≤ B ^ 2 ∧
      w (natDegreeIdentity D δ q g⁻¹ k - natDegreeIdentity D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (natDegreeIdentity D δ q (-g) k - natDegreeIdentity D δ q g k - subringIdentity D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk subringIdentity_58 hok hOrderEqBy ofMulPow_8 hj1 hAddIdentity_54
  have primeFactorsInProof_7 := hL K F D u hu w δ q h2 hap hfr
  have hom1 : subringIdentity D (1 : F) = 0 := by simp [Arithmetic.LevelSeven.subringIdentity]
  have hSubringIdentityEqArithmetic : subringIdentity D (-1 : F) = 0 := by simp [Arithmetic.LevelSeven.subringIdentity]
  have hSubringIdentityEqValuation : w (subringIdentity D g⁻¹) ≤ B := by rw [subringIdentityIdentity_219, Valuation.map_neg]; exact subringIdentity_58
  have hBallEqMemBallSelf : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have heightLeFinrank : ∀ x, w (jjImpl D δ x k) ≤ B → w (subringIdentity D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 h1Impl
    unfold Arithmetic.LevelSeven.size
    exact max_le h1 (max_le h1Impl hok)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (powBoundInProof_1255 (max_le ha hb)) _
  have hfg := powBoundInProof_1574 D w δ q hfr g k B hg hk hOrderEqBy subringIdentity_58 hok
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold Arithmetic.LevelSeven.natDegreeIdentity Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
    ring
  · have e1 := (primeFactorsInProof_7 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (primeFactorsInProof_7 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := heightLeFinrank 1 hj1 (by rw [hom1]; exact hBallEqMemBallSelf)
    have hf1 : w (natDegreeIdentity D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : natDegreeIdentity D δ q 1 k - natDegreeIdentity D δ q 1 k - natDegreeIdentity D δ q 1 k = -natDegreeIdentity D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have e1' := e1.trans (hmax _ _ (heightLeFinrank g hOrderEqBy subringIdentity_58) (heightLeFinrank g⁻¹ ofMulPow_8 hSubringIdentityEqValuation))
    have hf2 : w (2 * natDegreeIdentity D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : natDegreeIdentity D δ q g⁻¹ k - natDegreeIdentity D δ q g k = natDegreeIdentity D δ q 1 k - 2 * natDegreeIdentity D δ q g k -
        (natDegreeIdentity D δ q 1 k - natDegreeIdentity D δ q g k - natDegreeIdentity D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) e1'
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have e3Impl := (primeFactorsInProof_7 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at e3Impl
    have e4 := (primeFactorsInProof_7 (-1) k g hm1 hk hg).2.1
    have he : natDegreeIdentity D δ q (-g) k - natDegreeIdentity D δ q g k - subringIdentity D k ^ 2 =
        (natDegreeIdentity D δ q (-g) k - natDegreeIdentity D δ q (-1) k - natDegreeIdentity D δ q g k) +
          (natDegreeIdentity D δ q (-1) k - subringIdentity D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (e3Impl.trans (hmax _ _ (heightLeFinrank (-1) hAddIdentity_54 (by rw [hSubringIdentityEqArithmetic]; exact hBallEqMemBallSelf)) (heightLeFinrank g hOrderEqBy subringIdentity_58))) ?_
    exact e4.trans (mul_le_mul_right (powBoundInProof_1255 hok) _)

theorem subringIdentityIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_55 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  have h := subringIdentityIdentity_46 D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  rw [h1] at h
  linear_combination -h

theorem subringIdentityIdentity_129 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  rw [div_eq_mul_inv, subringIdentityIdentity_46 D g h⁻¹ hg (inv_ne_zero hh),
    subringIdentityIdentity_55 D h hh]
  ring

theorem subringIdentityLeB {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (subringIdentity D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (subringIdentity D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [subringIdentity]
    · exact hs x hx
  | one => simp [subringIdentity]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, subringIdentityIdentity_46 D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, subringIdentityIdentity_55 D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem bBound_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (hKLePow : w (subringIdentity D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (jjImpl D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (jjImpl D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (subringIdentityIdentity_122 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans hKLePow
    · exact hs x hx
  | one =>
    have h := (subringIdentityIdentity_122 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans hKLePow
  | mul x y _ _ ihx ihy =>
    have h := (subringIdentityIdentity_122 D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : jjImpl D δ ((x : F) * y) k =
        (jjImpl D δ ((x : F) * y) k - jjImpl D δ x k - jjImpl D δ y k) + jjImpl D δ x k + jjImpl D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans hKLePow) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (subringIdentityIdentity_122 D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (subringIdentityIdentity_122 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : jjImpl D δ (x : F)⁻¹ k =
        jjImpl D δ 1 k - (jjImpl D δ ((x : F) * (x : F)⁻¹) k - jjImpl D δ x k - jjImpl D δ (x : F)⁻¹ k) -
          jjImpl D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans hKLePow) (h.trans hKLePow)) ih

theorem subgroupLeB {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (subringIdentity D (a : F)) ≤ B)
    (hJImpl : ∀ a ∈ s, ∀ b ∈ s, w (jjImpl D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (jjImpl D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (jjImpl D δ (b : F) c) ≤ B := fun c hc =>
    bBound_27 D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => hJImpl x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (jjImpl D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(subringIdentityIdentity_122 D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact bBound_27 D w δ hap B b b.ne_zero (subringIdentityLeB D w B s hO b hb) s h2
    a ha

theorem unfoldEqInProof_36 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : natDegreeIdentity D δ q g k = natDegreeIdentity D δ q k g := by
  unfold natDegreeIdentity
  rw [(subringIdentityIdentity_122 D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem valueEqZero_1018 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g : F)
    (hg : g ≠ 0) : jjImpl D δ g g = 0 := by
  have h := (subringIdentityIdentity_122 D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * jjImpl D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem subringIdentityBound_21 : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (subringIdentity D x) ≤ B → w (subringIdentity D y) ≤ B → w (subringIdentity D z) ≤ B → w (jjImpl D δ x y) ≤ B →
    w (jjImpl D δ x z) ≤ B → w (jjImpl D δ z y) ≤ B →
    w (natDegreeIdentity D δ q (-x / z) (-y / z) - natDegreeIdentity D δ q (-x) (-y) - natDegreeIdentity D δ q (-x) (-z) -
      natDegreeIdentity D δ q (-z) (-y) - subringIdentity D (x / z) ^ 2 - subringIdentity D (y / z) ^ 2 - subringIdentity D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz subringIdentity_59 hPrimrecSuccEqZero_6 hAevalMembershipLeOne hxy hxz hzy
  have fieldRangeInProof_4 := hL K F D u hu w δ q h2 hap hfr
  have hB := subringIdentityIdentity_162 hL K F D u hu w δ q h2 hap hfr
  have hSMemO : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (subringIdentity D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → jjImpl D δ g k = -jjImpl D δ k g := fun g k hg hk =>
    (subringIdentityIdentity_122 D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (jjImpl D δ g g) ≤ B := fun g hg => by
    rw [valueEqZero_1018 D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have hsJImpl : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (jjImpl D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have hJImpl := subgroupLeB D w δ hap B _ hSMemO hsJImpl
  have hO := subringIdentityLeB D w B _ hSMemO
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have valuationBound : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have idealMvPolynomial : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have gMemIdeal := Subgroup.mul_mem _ m1 valuationBound
  have divisorsImageInr := Subgroup.mul_mem _ m1 my
  have hSubgroupIdentity_18 := Subgroup.inv_mem _ idealMvPolynomial
  have hSubgroupIdentity_19 := Subgroup.mul_mem _ divisorsImageInr hSubgroupIdentity_18
  have finsuppAntidiagIffDegree := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have mvPolynomialBound_4 : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have ratFunc_6 : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have hUnitsIdentity_6 : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have hUnitsIdentity_7 : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have zeroLocusGt : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have zeroLeInr : ((-1 : Fˣ) : F) = -1 := by simp
  have SubmoduleExpSymCondition_2 : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (jjImpl D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact hJImpl a ha b hb
  have valuationSubringComap_2 : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (subringIdentity D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hLtInProof_16 : -y / z ≠ 0 := div_ne_zero hY hz
  have hImageMonoIdentity := valuationSubringComap_2 _ _ gMemIdeal mvPolynomialBound_4
  have hRatFuncIdentity := valuationSubringComap_2 _ _ divisorsImageInr ratFunc_6
  have hOfMulPow_5 := valuationSubringComap_2 _ _ hSubgroupIdentity_18 hUnitsIdentity_6
  have hOfMulPow_4 := valuationSubringComap_2 _ _ hSubgroupIdentity_19 hUnitsIdentity_7
  have sz : ∀ g k : F, w (jjImpl D δ g k) ≤ B → w (subringIdentity D g) ≤ B → w (subringIdentity D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have valuationBoundEqPderiv : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((fieldRangeInProof_4 (-x) (-y / z) z⁻¹ hX hLtInProof_16 hzi).1).trans (valuationBoundEqPderiv _ _
    (sz _ _ (SubmoduleExpSymCondition_2 _ _ _ _ gMemIdeal hSubgroupIdentity_19 mvPolynomialBound_4 hUnitsIdentity_7) hImageMonoIdentity hOfMulPow_4) (sz _ _ (SubmoduleExpSymCondition_2 _ _ _ _ hSubgroupIdentity_18 hSubgroupIdentity_19 hUnitsIdentity_6 hUnitsIdentity_7) hOfMulPow_5 hOfMulPow_4))
  have e2 := ((fieldRangeInProof_4 (-y) (-x) z⁻¹ hY hX hzi).1).trans (valuationBoundEqPderiv _ _
    (sz _ _ (SubmoduleExpSymCondition_2 _ _ _ _ divisorsImageInr gMemIdeal ratFunc_6 mvPolynomialBound_4) hRatFuncIdentity hImageMonoIdentity) (sz _ _ (SubmoduleExpSymCondition_2 _ _ _ _ hSubgroupIdentity_18 gMemIdeal hUnitsIdentity_6 mvPolynomialBound_4) hOfMulPow_5 hImageMonoIdentity))
  have e3Impl := ((fieldRangeInProof_4 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (valuationBoundEqPderiv _ _
    (sz _ _ (SubmoduleExpSymCondition_2 _ _ _ _ divisorsImageInr hSubgroupIdentity_18 ratFunc_6 hUnitsIdentity_6) hRatFuncIdentity hOfMulPow_5) (sz _ _ (SubmoduleExpSymCondition_2 _ _ _ _ hSubgroupIdentity_18 hSubgroupIdentity_18 hUnitsIdentity_6 hUnitsIdentity_6) hOfMulPow_5 hOfMulPow_5))
  have e4 := ((fieldRangeInProof_4 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' hOfMulPow_5 2))
  have mvPolynomialBound_3 := hB z (-x) B hz hX hAevalMembershipLeOne hImageMonoIdentity (SubmoduleExpSymCondition_2 _ _ _ _ idealMvPolynomial gMemIdeal zeroLocusGt mvPolynomialBound_4) (SubmoduleExpSymCondition_2 _ _ _ _ hSubgroupIdentity_18 gMemIdeal hUnitsIdentity_6 mvPolynomialBound_4)
    (SubmoduleExpSymCondition_2 _ _ _ _ finsuppAntidiagIffDegree gMemIdeal c1 mvPolynomialBound_4) (SubmoduleExpSymCondition_2 _ _ _ _ m1 gMemIdeal zeroLeInr mvPolynomialBound_4)
  have toNNRealInProof_4 := hB z (-y) B hz hY hAevalMembershipLeOne hRatFuncIdentity (SubmoduleExpSymCondition_2 _ _ _ _ idealMvPolynomial divisorsImageInr zeroLocusGt ratFunc_6) (SubmoduleExpSymCondition_2 _ _ _ _ hSubgroupIdentity_18 divisorsImageInr hUnitsIdentity_6 ratFunc_6)
    (SubmoduleExpSymCondition_2 _ _ _ _ finsuppAntidiagIffDegree divisorsImageInr c1 ratFunc_6) (SubmoduleExpSymCondition_2 _ _ _ _ m1 divisorsImageInr zeroLeInr ratFunc_6)
  have e5 := mvPolynomialBound_3.2.2.1
  have e6 := mvPolynomialBound_3.2.2.2
  have e7Impl := toNNRealInProof_4.2.2.1
  have e8 := toNNRealInProof_4.2.2.2
  rw [← div_eq_mul_inv, unfoldEqInProof_36 D w δ q hap (-x) (-y / z) hX hLtInProof_16,
    unfoldEqInProof_36 D w δ q hap z⁻¹ (-y / z) hzi hLtInProof_16] at e1
  rw [← div_eq_mul_inv, unfoldEqInProof_36 D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, unfoldEqInProof_36 D w δ q hap (-y) z⁻¹ hY hzi] at e3Impl
  rw [subringIdentityIdentity_55 D z hz] at e4
  rw [unfoldEqInProof_36 D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    subringIdentityIdentity_129 D x] at e6
  rw [subringIdentityIdentity_129 D y] at e8
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have eRImpl : w (2 * (-(subringIdentity D x * subringIdentity D x) - subringIdentity D y * subringIdentity D y + subringIdentity D x * subringIdentity D z + subringIdentity D y * subringIdentity D z -
      subringIdentity D z * subringIdentity D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ hPrimrecSuccEqZero_6 hPrimrecSuccEqZero_6)) (pr _ _ subringIdentity_59 hAevalMembershipLeOne)) (pr _ _ hPrimrecSuccEqZero_6 hAevalMembershipLeOne))
      (pr _ _ hAevalMembershipLeOne hAevalMembershipLeOne)
    rw [Valuation.map_neg]
    exact pr _ _ subringIdentity_59 subringIdentity_59
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) e5) e6
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 e3Impl) e7Impl) e8
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 e4) eRImpl
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [subringIdentityIdentity_168 D x z hx hz, subringIdentityIdentity_168 D y z hy hz]
  ring

theorem unfoldArithmeticEq_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    natDegreeIdentity D δ q g k = natDegreeIdentity D δ q k g := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring

theorem subringIdentityIdentity_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (a * b) = subringIdentity D a + subringIdentity D b := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_140 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem negOneMulValuationLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (hok : w (subringIdentity D k) ≤ B) (hj : w (jjImpl D δ g k) ≤ B) :
    w (jjImpl D δ (-g) k) ≤ B ∧ w (jjImpl D δ g⁻¹ k) ≤ B ∧ w (jjImpl D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := subringIdentityIdentity_122 D w δ hap (-1) g k (by norm_num) hg hk
    have e : jjImpl D δ (-g) k = (jjImpl D δ (-1 * g) k - jjImpl D δ (-1) k - jjImpl D δ g k) +
        jjImpl D δ (-1) k + jjImpl D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans hok) (h2.trans hok)) hj
  · obtain ⟨h1, -, h3, -⟩ := subringIdentityIdentity_122 D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : jjImpl D δ g⁻¹ k = -(jjImpl D δ (g⁻¹ * g) k - jjImpl D δ g⁻¹ k - jjImpl D δ g k) +
        jjImpl D δ 1 k - jjImpl D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans hok)) hj
    rw [Valuation.map_neg]
    exact h1.trans hok
  · have e : jjImpl D δ k g = -jjImpl D δ g k := by
      unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem subringIdentityBound_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (subringIdentity_58 : w (subringIdentity D g) ≤ B) (hok : w (subringIdentity D k) ≤ B)
    (hj : w (jjImpl D δ g k) ≤ B) :
    w (subringIdentity D (-g)) ≤ B ∧ w (subringIdentity D (-k)) ≤ B ∧ w (jjImpl D δ (-g) (-k)) ≤ B ∧
      w (jjImpl D δ (-g)⁻¹ (-k)) ≤ B ∧ w (jjImpl D δ 1 (-k)) ≤ B ∧ w (jjImpl D δ (-1) (-k)) ≤ B := by
  have valuationSubringInProof_2 : -g ≠ 0 := neg_ne_zero.2 hg
  have mulIdentity_16 : -k ≠ 0 := neg_ne_zero.2 hk
  have rationalPointAlgebraicNumbersMem : w (subringIdentity D (-g)) ≤ B := by rw [subringIdentityIdentity_140]; exact subringIdentity_58
  have ok : w (subringIdentity D (-k)) ≤ B := by rw [subringIdentityIdentity_140]; exact hok
  have a1 := (negOneMulValuationLe D w δ hap g k B hg hk hok hj).1
  have a2 := (negOneMulValuationLe D w δ hap (-g) k B valuationSubringInProof_2 hk hok a1).2.2
  have a3 := (negOneMulValuationLe D w δ hap k (-g) B hk valuationSubringInProof_2 rationalPointAlgebraicNumbersMem a2).1
  have a4Impl := (negOneMulValuationLe D w δ hap (-k) (-g) B mulIdentity_16 valuationSubringInProof_2 rationalPointAlgebraicNumbersMem a3).2.2
  have ackBound_2 := (negOneMulValuationLe D w δ hap (-g) (-k) B valuationSubringInProof_2 mulIdentity_16 ok a4Impl).2.1
  obtain ⟨-, h2, h3, -⟩ := subringIdentityIdentity_122 D w δ hap 1 1 (-k) one_ne_zero one_ne_zero mulIdentity_16
  exact ⟨rationalPointAlgebraicNumbersMem, ok, a4Impl, ackBound_2, h3.trans ok, h2.trans ok⟩

theorem equivBound_6 : ModelCondition → Val fun D u w δ q => ∀ B : Γ, (∀ i j, w (subringIdentity D (u i / u j)) ≤ B) →
    w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (prodMemF D δ q u + prodMemF D δ q (u ∘ Equiv.swap 0 1) + prodMemF D δ q (u ∘ Equiv.swap 0 2) +
      prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - gam D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 hj3Impl
  have hNeInProof := hu.ne
  have hWittVectorEqBy : u 1 / u 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hDivNeZeroDistinct_10 : u 0 / u 3 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 3)
  have hWittVectorEqBy_2 : u 2 / u 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
  have hC := subringIdentityBound_21 hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    hWittVectorEqBy hDivNeZeroDistinct_10 hWittVectorEqBy_2 (hom 1 3) (hom 0 3) (hom 2 3) hj3Impl hj1
    (negOneMulValuationLe D w δ hap _ _ B hDivNeZeroDistinct_10 hWittVectorEqBy_2 (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [hNeInProof 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [hNeInProof 3]
  have e3Impl : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [hNeInProof 3]
  have e4 : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [hNeInProof 3]
  rw [e1, e2, e3Impl, e4] at hC
  simp only [← neg_div] at hC
  rw [unfoldArithmeticEq_14 D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : prodMemF D δ q u = natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : prodMemF D δ q (u ∘ Equiv.swap 0 1) = natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have h3Impl : prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : subringIdentity D (u 0 / u 1) = subringIdentity D (u 0 / u 2) - subringIdentity D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [hNeInProof 1, hNeInProof 2]
    rw [e, subringIdentityIdentity_73 D _ _ (div_ne_zero (hNeInProof 0) (hNeInProof 1))
      (div_ne_zero (hNeInProof 1) (hNeInProof 2))]
    ring
  have key : prodMemF D δ q u + prodMemF D δ q (u ∘ Equiv.swap 0 1) + prodMemF D δ q (u ∘ Equiv.swap 0 2) +
      prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - gam D u ^ 2 =
      (natDegreeIdentity D δ q (-u 1 / u 2) (-u 0 / u 2) - natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) -
        natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) - natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) -
        subringIdentity D (u 1 / u 2) ^ 2 - subringIdentity D (u 0 / u 2) ^ 2 - subringIdentity D (u 2 / u 3) ^ 2) +
      2 * (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) + natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) +
        natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) + subringIdentity D (u 1 / u 2) * subringIdentity D (u 0 / u 2) -
        subringIdentity D (u 0 / u 2) * subringIdentity D (u 2 / u 3) + subringIdentity D (u 1 / u 2) * subringIdentity D (u 2 / u 3)) := by
    rw [h0, h1, h2', h3Impl]
    unfold Arithmetic.LevelSeven.gam
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (subringIdentity D g) ≤ B → w (subringIdentity D k) ≤ B →
      w (jjImpl D δ g k) ≤ B → w (natDegreeIdentity D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk subringIdentity_58 hok hj
    obtain ⟨a, b, c, d, e, f⟩ := subringIdentityBound_20 D w δ hap g k B hg hk subringIdentity_58 hok hj
    exact (subringIdentityIdentity_162 hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have hcoordEach := hF _ _ hWittVectorEqBy hWittVectorEqBy_2 (hom 1 3) (hom 2 3) hj1
  have NumberFieldLamCondition := hF _ _ hDivNeZeroDistinct_10 hWittVectorEqBy_2 (hom 0 3) (hom 2 3) hj2
  have hscalarImpl := hF _ _ hWittVectorEqBy hDivNeZeroDistinct_10 (hom 1 3) (hom 0 3) hj3Impl
  simp only [← neg_div] at hcoordEach NumberFieldLamCondition hscalarImpl
  have hB2 : ∀ i j k l : Fin 4, w (subringIdentity D (u i / u j) * subringIdentity D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) + natDegreeIdentity D δ q (-u 0 / u 3) (-u 2 / u 3) +
      natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) + subringIdentity D (u 1 / u 2) * subringIdentity D (u 0 / u 2) -
      subringIdentity D (u 0 / u 2) * subringIdentity D (u 2 / u 3) + subringIdentity D (u 1 / u 2) * subringIdentity D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ hcoordEach NumberFieldLamCondition) hscalarImpl) (hB2 1 2 0 2)) (hB2 0 2 2 3)) (hB2 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem unfoldArithmeticEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  ring

theorem unfoldArithmeticEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  rw [unfoldArithmeticEq_10 D δ g h]
  ring

theorem sizeLeB {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (subringIdentity D g) ≤ B) (hh' : w (subringIdentity D h) ≤ B) (hj : w (jjImpl D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold Arithmetic.LevelSeven.size
  rw [unfoldArithmeticEq_10 D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem powBoundInProof_1918 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = maxCoordinateValuation w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (maxCoordinateValuation w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have hNeInProof : maxCoordinateValuation w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (maxCoordinateValuation w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * maxCoordinateValuation w u ^ 2) * (maxCoordinateValuation w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (maxCoordinateValuation w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (maxCoordinateValuation w u ^ 2), mul_inv_cancel₀ hNeInProof, mul_one]

theorem maxLePow_28 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = maxCoordinateValuation w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (maxCoordinateValuation w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (unfoldLeSupLe w u a) hs
  · exact mul_le_mul' (unfoldLeSupLe w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem equivBound_4 : CenterInvariant → Val fun D u w δ q => w (u 3) = maxCoordinateValuation w u → ∀ B : Γ,
    (∀ i j, w (subringIdentity D (u i / u j)) ≤ B) →
    w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * prodMemF D δ q u + (u 0 / u 3) ^ 2 * prodMemF D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * subringIdentity D (u 1 / u 3) * (subringIdentity D (u 0 / u 2) + subringIdentity D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * prodMemF D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * prodMemF D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom ofMulPow_7 ofMulPow_6 ofMulPow_5
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have b1Impl : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have b2Impl : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have b3Impl : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, c3Impl⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (jjImpl D δ h g) = w (jjImpl D δ g h) := fun g h => by
    rw [unfoldArithmeticEq_10 D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (equivSumComp D u hu _) w δ q h2 hap hfr
      (by rw [leAntisymmUnfoldEq_2]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, Arithmetic.LevelSeven.prodMemF, Arithmetic.LevelSeven.gam, a0, a1, a2, a3, b1Impl, b2Impl,
      b3Impl] at k
    have e : (u 2 / u 3) ^ 2 * prodMemF D δ q u + (u 0 / u 3) ^ 2 * prodMemF D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * subringIdentity D (u 1 / u 3) * (subringIdentity D (u 0 / u 2) + subringIdentity D (u 1 / u 3)) =
        (u 2 ^ 2 * natDegreeIdentity D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * natDegreeIdentity D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * subringIdentity D (u 1 / u 3) * (subringIdentity D (u 0 / u 2) + subringIdentity D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [Arithmetic.LevelSeven.prodMemF, Function.comp_apply, d1, d2, d3]
      rw [unfoldArithmeticEq_5 D δ q (-u 2 / u 3), unfoldArithmeticEq_5 D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine powBoundInProof_1918 w u hu3 h3 _ B (le_trans k ?_)
    refine maxLePow_28 w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact sizeLeB D w δ _ _ B (hom 2 3) (hom 1 3) ofMulPow_7
    · exact sizeLeB D w δ _ _ B (hom 0 3) (hom 1 3) ofMulPow_5
  · have k := (hK K F D (u ∘ c) (equivSumComp D u hu _) w δ q h2 hap
      hfr (by rw [leAntisymmUnfoldEq_2]; simpa [c3Impl] using h3)).2
    simp only [Function.comp_apply, Arithmetic.LevelSeven.prodMemF, Arithmetic.LevelSeven.gam, c0, c1, c2, c3Impl, b1Impl, b2Impl,
      b3Impl] at k
    have e : (u 2 / u 3) ^ 2 * prodMemF D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * prodMemF D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3)) =
        (u 2 ^ 2 * natDegreeIdentity D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * natDegreeIdentity D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [Arithmetic.LevelSeven.prodMemF, Function.comp_apply, b1Impl, b2Impl, b3Impl, d1, d2, d3]
      rw [unfoldArithmeticEq_5 D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine powBoundInProof_1918 w u hu3 h3 _ B (le_trans k ?_)
    refine maxLePow_28 w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact sizeLeB D w δ _ _ B (hom 2 3) (hom 0 3) ofMulPow_6
    · exact sizeLeB D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact ofMulPow_5)

theorem subringIdentityIdentity_150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : subringIdentity D (a / c) = subringIdentity D a - subringIdentity D c := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityEqZero_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNeInProof : ∀ i, u i ≠ 0) :
    u 0 * subringIdentity D (u 0) + u 1 * subringIdentity D (u 1) + u 2 * subringIdentity D (u 2) + u 3 * subringIdentity D (u 3) = 0 := by
  have h : ∀ i, u i * subringIdentity D (u i) = D (u i) := fun i => by
    unfold subringIdentity
    exact mul_div_cancel₀ _ (hNeInProof i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem powIdentity_820 {F : Type} [Field F] (b0Impl b1Impl b2Impl finsuppStrictBound w1Impl w2Impl submoduleExpSym H0 H1 H2 H3Impl : F)
    (hs : b0Impl + b1Impl + b2Impl + 1 = 0) (ht : b0Impl * finsuppStrictBound + b1Impl * w1Impl + b2Impl * w2Impl + submoduleExpSym = 0) :
    H2 - b2Impl ^ 2 * H3Impl + b2Impl * (finsuppStrictBound - w1Impl) * ((finsuppStrictBound - w1Impl) + (w2Impl - submoduleExpSym)) =
      -b2Impl ^ 2 * (H0 + H1 + H2 + H3Impl - ((finsuppStrictBound - w1Impl) + (w2Impl - submoduleExpSym)) ^ 2) +
        (b2Impl ^ 2 * H0 + b0Impl ^ 2 * H2 - b0Impl * b2Impl * (w1Impl - submoduleExpSym) * ((finsuppStrictBound - w2Impl) + (w1Impl - submoduleExpSym))) +
        (b2Impl ^ 2 * H1 + b1Impl ^ 2 * H2 - b1Impl * b2Impl * (finsuppStrictBound - submoduleExpSym) * ((w1Impl - w2Impl) + (finsuppStrictBound - submoduleExpSym))) +
        2 * (b0Impl * b1Impl - b2Impl) * H2 +
        2 * (b2Impl * ((w1Impl - w2Impl) * (b0Impl * (w1Impl - submoduleExpSym) + b1Impl * (finsuppStrictBound - submoduleExpSym)) -
          ((finsuppStrictBound - w1Impl) + (w2Impl - submoduleExpSym)) * (b0Impl * (finsuppStrictBound - w1Impl) + b2Impl * ((finsuppStrictBound - w1Impl) + (w2Impl - submoduleExpSym))))) := by
  linear_combination
    (-H2*b0Impl - H2*b1Impl + H2*b2Impl + H2 + b0Impl^2*b2Impl*finsuppStrictBound^2 + 2*b0Impl*b1Impl*b2Impl*finsuppStrictBound*w1Impl + 2*b0Impl*b2Impl^2*finsuppStrictBound*w2Impl
      + 2*b0Impl*b2Impl*finsuppStrictBound^2 - 2*b0Impl*b2Impl*finsuppStrictBound*w1Impl + b0Impl*b2Impl*finsuppStrictBound*w2Impl + b1Impl^2*b2Impl*w1Impl^2 + 2*b1Impl*b2Impl^2*w1Impl*w2Impl
      + 2*b1Impl*b2Impl*finsuppStrictBound*w1Impl - 2*b1Impl*b2Impl*w1Impl^2 + b1Impl*b2Impl*w1Impl*w2Impl + b2Impl^3*w2Impl^2 + 2*b2Impl^2*finsuppStrictBound*w2Impl - 2*b2Impl^2*w1Impl*w2Impl
      + b2Impl^2*w2Impl^2 + b2Impl*finsuppStrictBound^2 - 2*b2Impl*finsuppStrictBound*w1Impl + b2Impl*finsuppStrictBound*w2Impl + b2Impl*w1Impl^2 - b2Impl*w1Impl*w2Impl) * hs +
    (-b2Impl*(b0Impl^2*finsuppStrictBound + b0Impl*b1Impl*finsuppStrictBound + b0Impl*b1Impl*w1Impl + b0Impl*b2Impl*finsuppStrictBound + b0Impl*b2Impl*w2Impl + 3*b0Impl*finsuppStrictBound - 2*b0Impl*w1Impl + b0Impl*w2Impl
      - b0Impl*submoduleExpSym + b1Impl^2*w1Impl + b1Impl*b2Impl*w1Impl + b1Impl*b2Impl*w2Impl + 2*b1Impl*finsuppStrictBound - b1Impl*w1Impl + b1Impl*w2Impl - b1Impl*submoduleExpSym + b2Impl^2*w2Impl
      + 2*b2Impl*finsuppStrictBound - 2*b2Impl*w1Impl + 2*b2Impl*w2Impl - b2Impl*submoduleExpSym + finsuppStrictBound - w1Impl)) * ht

theorem subringIdentityLePow_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 H3Impl : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (hNeInProof : ∀ i, u i ≠ 0) (h3 : w (u 3) = maxCoordinateValuation w u) (hom : ∀ i j, w (subringIdentity D (u i / u j)) ≤ B)
    (hH2 : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + H3Impl - gam D u ^ 2) ≤ w 2 * B ^ 2)
    (hAddSubgroupBound : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * subringIdentity D (u 1 / u 3) * (subringIdentity D (u 0 / u 2) + subringIdentity D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * subringIdentity D (u 0 / u 3) * (subringIdentity D (u 1 / u 2) + subringIdentity D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * H3Impl + u 2 / u 3 * subringIdentity D (u 0 / u 1) * gam D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, subringIdentity D (u i / u j) = subringIdentity D (u i) - subringIdentity D (u j) := fun i j =>
    subringIdentityIdentity_150 D (hNeInProof i) (hNeInProof j)
  have hNeZeroIffDistinct_3 := hNeInProof 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * subringIdentity D (u 0) + u 1 / u 3 * subringIdentity D (u 1) + u 2 / u 3 * subringIdentity D (u 2) +
      subringIdentity D (u 3) = 0 := by
    have h := subringIdentityEqZero_9 D u hsum hNeInProof
    field_simp
    linear_combination h
  have e := powIdentity_820 (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (subringIdentity D (u 0)) (subringIdentity D (u 1))
    (subringIdentity D (u 2)) (subringIdentity D (u 3)) H0 H1 H2 H3Impl hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold gam at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hNeZeroIffDistinct_3)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ unfoldLeSupLe w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (subringIdentity D (u 0 / u 1) + subringIdentity D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have htargetInProof : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ hAddSubgroupBound) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) hH2
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (htargetInProof _ _ (hom 1 2) ?_) (htargetInProof _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem subringIdentityIdentity_137 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityEqZero_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNeInProof : ∀ i, u i ≠ 0) :
    u 0 * (subringIdentity D (u 0) - subringIdentity D (u 1)) + u 2 * (subringIdentity D (u 2) - subringIdentity D (u 1)) +
      u 3 * (subringIdentity D (u 3) - subringIdentity D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * subringIdentity D (u i) := fun i => by
    unfold Arithmetic.LevelSeven.subringIdentity
    field_simp [hNeInProof i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - subringIdentity D (u 1) * hsum

theorem equivSwapEqEquiv_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (hNeInProof : ∀ i, u i ≠ 0) :
    equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (prodMemF D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * subringIdentity D (u 0 / u 1) * gam D u) - 2 * subringIdentity D (u 0 / u 1) * subringIdentity D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have e3Impl : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := subringIdentityEqZero_6 D u hsum hNeInProof
  unfold equivSwap_2 Arithmetic.LevelSeven.gam
  rw [e0, e1, e2, e3Impl, subringIdentityIdentity_137 D (hNeInProof 1) (hNeInProof 3),
    subringIdentityIdentity_137 D (hNeInProof 1) (hNeInProof 2), subringIdentityIdentity_137 D (hNeInProof 0) (hNeInProof 1),
    subringIdentityIdentity_137 D (hNeInProof 2) (hNeInProof 3), subringIdentityIdentity_137 D (hNeInProof 3) (hNeInProof 2)]
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  generalize prodMemF D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize subringIdentity D (u 0) = a at *
  generalize subringIdentity D (u 1) = b at *
  generalize subringIdentity D (u 2) = c at *
  generalize subringIdentity D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem subringIdentityIdentity_180 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold Arithmetic.LevelSeven.subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * subringIdentity D x = D x := by
  unfold Arithmetic.LevelSeven.subringIdentity
  field_simp

theorem equivSwapEqEquiv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (hNeInProof : ∀ i, v i ≠ 0) :
    equivSwap_2 D δ q v - equivSwap_2 D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * prodMemF D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * prodMemF D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * subringIdentity D (v 0 / v 3) * gam D v) - 2 * subringIdentity D (v 0 / v 3) * subringIdentity D (v 2 / v 3) / v 1 := by
  have hvImpl : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * subringIdentity D (v 0) + v 1 * subringIdentity D (v 1) + v 2 * subringIdentity D (v 2) + v 3 * subringIdentity D (v 3) = 0 := by
    rw [subringIdentityIdentity_152 D _ (hNeInProof 0), subringIdentityIdentity_152 D _ (hNeInProof 1),
      subringIdentityIdentity_152 D _ (hNeInProof 2), subringIdentityIdentity_152 D _ (hNeInProof 3), ← map_add, ← map_add,
      ← map_add, hvImpl, map_zero]
  have e1 : prodMemF D δ q (v ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold Arithmetic.LevelSeven.prodMemF
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : prodMemF D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold Arithmetic.LevelSeven.prodMemF
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e3Impl : gam D (v ∘ Equiv.swap 1 2) = subringIdentity D (v 0 / v 2) + subringIdentity D (v 1 / v 3) := by
    unfold Arithmetic.LevelSeven.gam
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e4 : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e5 : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have e6 : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have e7Impl : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold equivSwap_2
  rw [e1, e2, e3Impl, e4, e5, e6, e7Impl]
  unfold Arithmetic.LevelSeven.gam
  have hn0Impl := hNeInProof 0
  have hn1 := hNeInProof 1
  have hn2 := hNeInProof 2
  have hn3 := hNeInProof 3
  rw [subringIdentityIdentity_180 D _ _ hn1 hn3, subringIdentityIdentity_180 D _ _ hn0Impl hn1,
    subringIdentityIdentity_180 D _ _ hn2 hn3, subringIdentityIdentity_180 D _ _ hn0Impl hn2,
    subringIdentityIdentity_180 D _ _ hn0Impl hn3]
  generalize natDegreeIdentity D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize natDegreeIdentity D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize subringIdentity D (v 0) = a at hS ⊢
  generalize subringIdentity D (v 1) = b at hS ⊢
  generalize subringIdentity D (v 2) = c at hS ⊢
  generalize subringIdentity D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, hvImpl]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem subringIdentityIdentity_148 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : subringIdentity D (-a) = subringIdentity D a := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem oneNeZeroNegNeZeroLe {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (hPrimrecSuccEqZero_4 : w (subringIdentity D a) ≤ B) (hobImpl : w (subringIdentity D b) ≤ B) (hba : w (jjImpl D δ b a) ≤ B) :
    w (jjImpl D δ a b) ≤ B ∧ w (jjImpl D δ (-a) (-b)) ≤ B := by
  have hab := (subLeMax_33.subringIdentityIdentity_122 D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (subLeMax_33.subringIdentityIdentity_122 D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    subLeMax_33.subringIdentityIdentity_122 D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    subLeMax_33.subringIdentityIdentity_122 D w δ hap (-1) b a (by norm_num) hb ha
  rw [subringIdentityIdentity_148, neg_one_mul] at h1
  rw [subringIdentityIdentity_148] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (jjImpl D δ (-b) a) ≤ B := by
    have e : jjImpl D δ (-b) a =
        (jjImpl D δ (-b) a - jjImpl D δ (-1) a - jjImpl D δ b a) + jjImpl D δ (-1) a + jjImpl D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans hPrimrecSuccEqZero_4) (h4.trans hPrimrecSuccEqZero_4)) hba
  rw [hnb] at h1
  have e' : jjImpl D δ (-a) (-b) =
      (jjImpl D δ (-a) (-b) - jjImpl D δ (-1) (-b) - -jjImpl D δ (-b) a) + jjImpl D δ (-1) (-b) -
        jjImpl D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans hobImpl) (h2.trans hobImpl)) hX

theorem powBoundInProof_1653 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : BoundMaxOfFnData w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (jjImpl D δ g h) ≤ B) (subringIdentity_58 : w (subringIdentity D g) ≤ B)
    (hOLeH : w (subringIdentity D h) ≤ B) : w (natDegreeIdentity D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold natDegreeIdentity
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (subringIdentity D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' hOLeH 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (subringIdentity D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' subringIdentity_58 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' subringIdentity_58 hOLeH

theorem subringIdentityIdentity_232 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (a / b) = subringIdentity D a - subringIdentity D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem equivBound_2 : CenterInvariant → Val fun D v w δ q => w (v 3) = maxCoordinateValuation w v → ∀ B : Γ,
    (∀ i j, w (subringIdentity D (v i / v j)) ≤ B) →
    w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (jjImpl D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * prodMemF D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * prodMemF D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * subringIdentity D (v 0 / v 3) * gam D v) ≤ w 2 * (maxCoordinateValuation w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v hvImpl w δ q h2 hap hfr h3 B hom hj1 hj2 hj3Impl
  have hNeInProof : ∀ i, v i ≠ 0 := hvImpl.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have e3Impl : v' 3 = v 3 := congrArg v (by decide)
  have hs' : SubMatrixRelEqCases D v' := equivSumComp D _ (equivSumComp D v hvImpl _) _
  have hn' : maxCoordinateValuation w v' = maxCoordinateValuation w v := by rw [hv', leAntisymmUnfoldEq_2, leAntisymmUnfoldEq_2]
  have h3Impl : w (v' 3) = maxCoordinateValuation w v' := by rw [e3Impl, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr h3Impl
  have hH : prodMemF D δ q (v' ∘ Equiv.swap 0 1) = prodMemF D δ q (v ∘ Equiv.swap 0 2) := by
    unfold prodMemF
    simp [v', Equiv.swap_apply_def]
  have hg' : gam D v' = subringIdentity D (v 1 / v 2) + subringIdentity D (v 0 / v 3) := by
    unfold gam
    rw [e0, e1, e2, e3Impl]
  have hg : gam D v = subringIdentity D (v 1 / v 2) + subringIdentity D (v 0 / v 3) + 2 * subringIdentity D (v 2 / v 1) := by
    unfold gam
    simp only [subringIdentityIdentity_232 D _ _ (hNeInProof _) (hNeInProof _)]
    ring
  rw [e0, e1, e2, e3Impl, hH, hg'] at hk
  obtain ⟨hOfMulPow_8, hOfMulPow_10⟩ := oneNeZeroNegNeZeroLe D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (hNeInProof 2) (hNeInProof 3)) (div_ne_zero (hNeInProof 0) (hNeInProof 3)) B (hom 2 3) (hom 0 3) hj2
  have hByIdentity_9 : w (prodMemF D δ q v') ≤ B ^ 2 := by
    unfold prodMemF
    rw [e1, e2, e3Impl, neg_div, neg_div]
    refine powBoundInProof_1653 D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (hNeInProof 2) (hNeInProof 3)))
      (neg_ne_zero.2 (div_ne_zero (hNeInProof 0) (hNeInProof 3))) B hOfMulPow_10 ?_ ?_
    · rw [subringIdentityIdentity_148]; exact hom 2 3
    · rw [subringIdentityIdentity_148]; exact hom 0 3
  have hviImpl : ∀ i, w (v i) ≤ maxCoordinateValuation w v := fun i => unfoldLeSupLe w v i
  have hOneLeSz : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le hOfMulPow_8 (max_le (hom 2 3) (hom 0 3))
  have hUnfoldIdentity_4 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le hj3Impl (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * subringIdentity D (v 0 / v 3))) ≤
      maxCoordinateValuation w v * B := by
    refine max_le (max_le (mul_le_mul' (hviImpl 2) hOneLeSz) (mul_le_mul' (hviImpl 1) hUnfoldIdentity_4)) ?_
    rw [map_mul]
    exact mul_le_mul' (hviImpl 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * prodMemF D δ q v' + v 1 ^ 2 * prodMemF D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * subringIdentity D (v 0 / v 3) * (subringIdentity D (v 1 / v 2) + subringIdentity D (v 0 / v 3))) ≤
      w 2 * (maxCoordinateValuation w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * prodMemF D δ q v') ≤ w 2 * (maxCoordinateValuation w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (hviImpl 2) 2) hByIdentity_9) _
  have hY : w (2 * v 1 * v 2 * subringIdentity D (v 0 / v 3) * subringIdentity D (v 2 / v 1)) ≤
      w 2 * (maxCoordinateValuation w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * subringIdentity D (v 0 / v 3) * subringIdentity D (v 2 / v 1) =
        2 * ((v 1 * subringIdentity D (v 0 / v 3)) * (v 2 * subringIdentity D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (hviImpl 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (hviImpl 2) (hom 2 1)
  have hT : v 1 ^ 2 * prodMemF D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * prodMemF D δ q v' -
      v 1 * v 2 * subringIdentity D (v 0 / v 3) * gam D v =
      (v 2 ^ 2 * prodMemF D δ q v' + v 1 ^ 2 * prodMemF D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * subringIdentity D (v 0 / v 3) * (subringIdentity D (v 1 / v 2) + subringIdentity D (v 0 / v 3))) -
      2 * v 2 ^ 2 * prodMemF D δ q v' - 2 * v 1 * v 2 * subringIdentity D (v 0 / v 3) * subringIdentity D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem unfoldSymbolEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : jjImpl D δ k g = -jjImpl D δ g k := by
  unfold jjImpl symbol
  rw [mul_comm k g]
  ring

theorem valueEqZero_829 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  simp

theorem bBound_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (jjImpl D δ g k) ≤ B) : w (jjImpl D δ k g) ≤ B := by
  rw [unfoldSymbolEq_4, Valuation.map_neg]
  exact h

theorem mulLeB_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (jjImpl D δ g k) ≤ B)
    (h2 : w (jjImpl D δ g' k) ≤ B) (hk' : w (subringIdentity D k) ≤ B) : w (jjImpl D δ (g * g') k) ≤ B := by
  have hA := (subringIdentityIdentity_122 D w δ hap g g' k hg hg' hk).1
  have e : jjImpl D δ (g * g') k =
      (jjImpl D δ (g * g') k - jjImpl D δ g k - jjImpl D δ g' k) + jjImpl D δ g k + jjImpl D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem bBound_28 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (jjImpl D δ g k) ≤ B) (hk' : w (subringIdentity D k) ≤ B) :
    w (jjImpl D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, hPowEqOneLePow_4, -⟩ := subringIdentityIdentity_122 D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : jjImpl D δ g⁻¹ k =
      jjImpl D δ 1 k - jjImpl D δ g k - (jjImpl D δ 1 k - jjImpl D δ g k - jjImpl D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (hPowEqOneLePow_4.trans hk') h1)) (hA.trans hk'))

theorem bBound_35 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (jjImpl D δ g k) ≤ B) (hk' : w (subringIdentity D k) ≤ B) :
    w (jjImpl D δ (-g) k) ≤ B := by
  have h := (subringIdentityIdentity_122 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact mulLeB_3 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem subringIdentityIdentity_195 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem powLeOne_19 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : BoundMaxOfFnData w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem powBoundInProof_1550 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : BoundMaxOfFnData w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (jjImpl D δ g h) ≤ B) (subringIdentity_58 : w (subringIdentity D g) ≤ B)
    (hOLeH : w (subringIdentity D h) ≤ B) : w (natDegreeIdentity D δ q g h) ≤ B ^ 2 := by
  unfold natDegreeIdentity
  have t1 : w (jjImpl D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * subringIdentity D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (powLeOne_19 w δ q hq g hg) (pow_le_pow_left' hOLeH 2)).trans_eq
      (one_mul _)
  have t3Impl : w (q h / h ^ 2 * subringIdentity D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (powLeOne_19 w δ q hq h hh) (pow_le_pow_left' subringIdentity_58 2)).trans_eq
      (one_mul _)
  have univPiFinset : w (subringIdentity D g * subringIdentity D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' subringIdentity_58 hOLeH
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) t3Impl)) univPiFinset)

theorem powBoundInProof_993 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (subringIdentity D (u i / u j)) ≤ B) (hj1 : w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (hj3Impl : w (jjImpl D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (jjImpl D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, BoundMaxOfFnData w δ q → w (natDegreeIdentity D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := hNeInProof 3
  have hXne : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (hNeInProof i) h3
  have hX : ∀ i j, w (jjImpl D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have famCondition_2 : u 3 / u 3 = 1 := div_self h3
    have honeImpl : ∀ j, w (jjImpl D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((subringIdentityIdentity_122 D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (hXne j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [valueEqZero_829, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact hj3Impl
      | exact bBound_31 D w δ _ _ B hj1
      | exact bBound_31 D w δ _ _ B hj2
      | exact bBound_31 D w δ _ _ B hj3Impl
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [famCondition_2]; exact honeImpl _)
         | (rw [famCondition_2]; exact bBound_31 D w δ _ _ B (honeImpl _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := hNeInProof a; have := hNeInProof c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (subringIdentity D k) ≤ B → (∀ i, w (jjImpl D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (jjImpl D δ (u a / u c) k) ≤ B := by
    intro k hk hok hik a c
    rw [hr a c]
    exact mulLeB_3 D w δ hap _ _ k (hXne a) (inv_ne_zero (hXne c)) hk B (hik a)
      (bBound_28 D w δ hap _ k (hXne c) hk B (hik c) hok) hok
  have hJImpl : ∀ a b c, w (jjImpl D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (hNeInProof b) (hNeInProof c)) (hom b c) (fun i => ?_) a c
    exact bBound_31 D w δ _ _ B
      (hL _ (hXne i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨hJImpl a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (hNeInProof a) (hNeInProof c)
  have hy : u b / u c ≠ 0 := div_ne_zero (hNeInProof b) (hNeInProof c)
  rw [neg_div, neg_div]
  refine powBoundInProof_1550 D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [subringIdentityIdentity_195]; exact hom a c) (by rw [subringIdentityIdentity_195]; exact hom b c)
  have hxy : w (jjImpl D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    bBound_35 D w δ hap _ _ hx hy B (hJImpl a b c) (hom b c)
  have hyx : w (jjImpl D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    bBound_35 D w δ hap _ _ hy (neg_ne_zero.2 hx) B (bBound_31 D w δ _ _ B hxy)
      (by rw [subringIdentityIdentity_195]; exact hom a c)
  exact bBound_31 D w δ _ _ B hyx

theorem mulBoundInProof_408 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = maxCoordinateValuation w u) (h3 : w (u 3) = maxCoordinateValuation w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := unfoldLeSupLe w u 0
  have hb := unfoldLeSupLe w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem maxUnivLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (h2 : w (u 2) = maxCoordinateValuation w u)
    (h3 : w (u 3) = maxCoordinateValuation w u) :
    maxUniv_2 D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) * maxCoordinateValuation w u ^ 2 := by
  set M := max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := maxCoordinateValuation w u with hN
  have inlInr : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 2)
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have hprodImpl : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (subringIdentity D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : subringIdentity D (u i / u i) = 0 := by
        rw [div_self (hNeInProof i)]; unfold Arithmetic.LevelSeven.subringIdentity; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold Arithmetic.LevelSeven.pp at hpp
      rw [div_le_iff₀ (pow_pos hNLeP 2), map_mul, map_mul, map_pow] at hpp
      calc w (subringIdentity D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (subringIdentity D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (mulBoundInProof_408 w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (jjImpl D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [leAntisymmUnfoldEq_2, ← hN, hpc, div_le_iff₀ (pow_pos hNLeP 4), map_mul, map_pow, hprodImpl] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos hNLeP 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have hk0Impl := hjk 0
  have hk1Impl := hjk 1
  have hk2Impl := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at hk0Impl hk1Impl hk2Impl
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at hk0Impl hk1Impl hk2Impl
  unfold maxUniv_2
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ hk0Impl (key _ _ hk1Impl hk2Impl))

theorem maxBound_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (h2 : w (u 2) = maxCoordinateValuation w u)
    (h3 : w (u 3) = maxCoordinateValuation w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * maxUniv_2 D w δ u ^ 2 / maxCoordinateValuation w u ^ 2)) :
    isUnitIffEval w u X ≤ w 2 ^ 49 *
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := maxUnivLeMax D w δ u hNeInProof h2 h3
  rw [← hM] at hB
  set N := maxCoordinateValuation w u with hN
  set ElimInlCondition := maxUniv_2 D w δ u with hOneBound_30
  have inlInr : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 2)
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have hprodImpl : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, hprodImpl]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * ElimInlCondition ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (ElimInlCondition ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos hNLeP 6)).mpr (pow_le_pow_left' (unfoldLeSupLe w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem subringIdentityLeMax_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (subringIdentity D (u i / u j)) ^ 7 ≤
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) * maxCoordinateValuation w u ^ 2 := by
  have hN : 0 < maxCoordinateValuation w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0))) (unfoldLeSupLe w u 0)
  have hpp : pp D w u i j ≤
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold Arithmetic.LevelSeven.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem maxBound_65 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hNeInProof : ∀ i, u i ≠ 0) (h2 : w (u 2) = maxCoordinateValuation w u)
    (h3 : w (u 3) = maxCoordinateValuation w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = maxCoordinateValuation w u)
    (hb : w (u b) = maxCoordinateValuation w u) (X : F)
    (hX : w X ≤ w 2 * (w (subringIdentity D (u 0 / u a)) * w (subringIdentity D (u a / u b)) / maxCoordinateValuation w u)) :
    isUnitIffEval w u X ≤ w 2 ^ 49 *
      max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hMulEqTrace : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact unfoldLeSupLe w u 1
  have h1 := subringIdentityLeMax_3 D w δ u hNeInProof 0 a
  have h2' := subringIdentityLeMax_3 D w δ u hNeInProof a b
  rw [hb] at h2'
  set M := max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := maxCoordinateValuation w u with hN
  have inlInr : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 2)
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have hZ0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hZp : 0 < w (u 0) := zero_lt_iff.mpr hZ0
  have hA0Impl : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNeInProof a)
  have hLamMembership : 0 < w (u a) := zero_lt_iff.mpr hA0Impl
  have hprodImpl : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set IdealMvPolynomialCondition_5 := w (subringIdentity D (u 0 / u a)) with hO1
  set OfFunCondition := w (subringIdentity D (u a / u b)) with hO2
  set Z := w (u 0) with hZImpl
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hZp, hprodImpl]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (IdealMvPolynomialCondition_5 * OfFunCondition / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * IdealMvPolynomialCondition_5 ^ 7) * (A * N * OfFunCondition ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos hLamMembership 2)).mpr (pow_le_pow_left' hMulEqTrace 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold isUnitIffEval
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end subLeMax_33

theorem unfoldPowLePowLeftLe_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : isUnitIffEval w u X ≤ isUnitIffEval w u Y := by
  unfold isUnitIffEval
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem subLeMax_15 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    isUnitIffEval w u (X - Y) ≤ max (isUnitIffEval w u X) (isUnitIffEval w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (unfoldPowLePowLeftLe_3 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (unfoldPowLePowLeftLe_3 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem subringIdentityLeMaxUniv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (subringIdentity D (u i / u j)) ≤ maxUniv_2 D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (subringIdentity D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem equivSwapLeMax (hA : AlgImpl) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q)
    (hu2 : w (u 2) = maxCoordinateValuation w u) (hu3 : w (u 3) = maxCoordinateValuation w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (ht1Impl : τ 1 = 1 ∨ w (u (τ 1)) = maxCoordinateValuation w u) (ht2Impl : w (u (τ 2)) = maxCoordinateValuation w u)
    (addBound_7 : w (u (τ 3)) = maxCoordinateValuation w u) :
    isUnitIffEval w u (equivSwap_2 D δ q (u ∘ τ) - equivSwap_2 D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hvImpl : SubMatrixRelEqCases D (u ∘ τ) := equivSumComp D u hu τ
  have hValuationLeOne : maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := leAntisymmUnfoldEq_2 w u τ
  have hom : ∀ i j, w (subringIdentity D ((u ∘ τ) i / (u ∘ τ) j)) ≤ maxUniv_2 D w δ u :=
    fun i j => subringIdentityLeMaxUniv D w δ u (τ i) (τ j)
  have hJImpl := subLeMax_33.powBoundInProof_993 D w δ hap u hu.ne (maxUniv_2 D w δ u)
    (subringIdentityLeMaxUniv D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (jjImpl D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ maxUniv_2 D w δ u :=
    (hJImpl (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (jjImpl D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ maxUniv_2 D w δ u :=
    (hJImpl (τ 0) (τ 2) (τ 3)).1
  have hj3Impl : w (jjImpl D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ maxUniv_2 D w δ u :=
    (hJImpl (τ 1) (τ 0) (τ 3)).1
  have hOneIdentity_14 : w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by rw [hValuationLeOne]; exact addBound_7
  have hC := subLeMax_33.equivBound_6 hA.2.1 K F D (u ∘ τ) hvImpl w δ q h2 hap hfr _ hom hj1 hj2 hj3Impl
  obtain ⟨hEquivBound_4, hEquivBound_3⟩ := subLeMax_33.equivBound_4 hA.2.2.1 K F D (u ∘ τ) hvImpl w δ q h2 hap hfr hOneIdentity_14
    _ hom hj1 hj2 hj3Impl
  have hH2 : w (prodMemF D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ maxUniv_2 D w δ u ^ 2 :=
    (hJImpl (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := subLeMax_33.subringIdentityLePow_6 D w (u ∘ τ) _ _ _ _ _ hvImpl.eq hvImpl.ne hOneIdentity_14 hom hH2 hC hEquivBound_4 hEquivBound_3
  rw [subLeMax_33.equivSwapEqEquiv_2 D δ q (u ∘ τ) hvImpl.eq hvImpl.ne]
  have hn0Impl : maxCoordinateValuation w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (subLeMax_15 w u _ _).trans (max_le ?_ ?_)
  · apply subLeMax_33.maxBound_100 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, ht2Impl]
    calc w (u 0) / maxCoordinateValuation w u ^ 2 * w _ ≤ w (u 0) / maxCoordinateValuation w u ^ 2 * (w 2 * maxUniv_2 D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply subLeMax_33.maxBound_65 D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) ht1Impl ht2Impl
    show w (2 * subringIdentity D (u (τ 0) / u (τ 1)) * subringIdentity D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, addBound_7, mul_assoc, mul_div_assoc]

theorem equivSwapLeMax_2 (hA : AlgImpl) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q)
    (hu2 : w (u 2) = maxCoordinateValuation w u) (hu3 : w (u 3) = maxCoordinateValuation w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (ht1Impl : w (u (τ 1)) = maxCoordinateValuation w u) (ht2Impl : w (u (τ 2)) = maxCoordinateValuation w u) (addBound_7 : w (u (τ 3)) = maxCoordinateValuation w u) :
    isUnitIffEval w u (equivSwap_2 D δ q (u ∘ τ) - equivSwap_2 D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hvImpl : SubMatrixRelEqCases D (u ∘ τ) := equivSumComp D u hu τ
  have hValuationLeOne : maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := leAntisymmUnfoldEq_2 w u τ
  have hom : ∀ i j, w (subringIdentity D ((u ∘ τ) i / (u ∘ τ) j)) ≤ maxUniv_2 D w δ u :=
    fun i j => subringIdentityLeMaxUniv D w δ u (τ i) (τ j)
  have hJImpl := subLeMax_33.powBoundInProof_993 D w δ hap u hu.ne (maxUniv_2 D w δ u)
    (subringIdentityLeMaxUniv D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hOneIdentity_14 : w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by rw [hValuationLeOne]; exact addBound_7
  have hR := subLeMax_33.equivBound_2 hA.2.2.1 K F D (u ∘ τ) hvImpl w δ q h2 hap hfr hOneIdentity_14 _ hom
    (hJImpl (τ 1) (τ 2) (τ 3)).1 (hJImpl (τ 0) (τ 2) (τ 3)).1 (hJImpl (τ 1) (τ 0) (τ 3)).1
  rw [hValuationLeOne] at hR
  rw [subLeMax_33.equivSwapEqEquiv D δ q (u ∘ τ) hvImpl.eq hvImpl.ne]
  have hn0Impl : maxCoordinateValuation w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (subLeMax_15 w u _ _).trans (max_le ?_ ?_)
  · apply subLeMax_33.maxBound_100 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, ht1Impl, ht2Impl]
    calc w (u 0) / (maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2) * w _ ≤
          w (u 0) / (maxCoordinateValuation w u ^ 2 * maxCoordinateValuation w u ^ 2) * (w 2 * (maxCoordinateValuation w u * maxUniv_2 D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply subLeMax_33.maxBound_65 D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr addBound_7) ht2Impl
    show w (2 * subringIdentity D (u (τ 0) / u (τ 3)) * subringIdentity D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, ht1Impl, ← inv_div (u (τ 2)) (u (τ 3)), subringIdentityIdentity_219,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem addLeMax_26 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    isUnitIffEval w u (X + Y) ≤ max (isUnitIffEval w u X) (isUnitIffEval w u Y) := by
  have h := subLeMax_15 w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (unfoldPowLePowLeftLe_3 w u _ _ (by rw [Valuation.map_neg])))

theorem equivIdentity_30 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem jIdentity_16 : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem equivSwapLeMax_3 (hA : AlgImpl) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q)
    (hu1 : w (u 1) = maxCoordinateValuation w u) (hu2 : w (u 2) = maxCoordinateValuation w u) (hu3 : w (u 3) = maxCoordinateValuation w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    isUnitIffEval w u (equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have hbig : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = maxCoordinateValuation w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases jIdentity_16 _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      isUnitIffEval w u (equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      isUnitIffEval w u (equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ ⇑(τ * s)) =
        (equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ τ)) +
          (equivSwap_2 D δ q (u ∘ τ) - equivSwap_2 D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (addLeMax_26 w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact equivSwapLeMax hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (hbig τ hτ 1 (by decide))) (hbig τ hτ 2 (by decide)) (hbig τ hτ 3 (by decide))
    · exact equivSwapLeMax_2 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (hbig τ hτ 1 (by decide)) (hbig τ hτ 2 (by decide)) (hbig τ hτ 3 (by decide))
  have colIdentityMemValuationSubring : isUnitIffEval w u (equivSwap_2 D δ q u - equivSwap_2 D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, integralIdentityEq]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) colIdentityMemValuationSubring
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) colIdentityMemValuationSubring
  have BallEncardCondition := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have BallSigCondition := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have BallDifferentiableOnCondition := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) BallSigCondition
  rcases equivIdentity_30 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact colIdentityMemValuationSubring
  · exact A1
  · exact A2
  · exact BallEncardCondition
  · exact BallSigCondition
  · exact BallDifferentiableOnCondition

theorem subLeMax_33 : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w (u 0) < maxCoordinateValuation w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  refine subLeMax_9 ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u hPowEqBy_76
    exact equivSwapLeMax hA D u hu w δ q h2 hap hfr h2u hPowEqBy_76 1 rfl (Or.inl rfl) h2u hPowEqBy_76
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ hUnitsGt h2u hPowEqBy_76 σ hσ
    exact equivSwapLeMax_3 hA D u hu w δ q h2 hap hfr hUnitsGt h2u hPowEqBy_76 σ hσ

theorem sumLeB_12 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (sumLeB_12 w B l fun z hz => h z (by simp [hz])))

theorem bBound_50 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact sumLeB_12 w B l h

theorem valueNeZero_658 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem valueEqZero_1412 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem mulOneOneMulLe_10 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem addNegCancelValuationLe_7 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, valueEqZero_1412 w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (mulOneOneMulLe_10 w δ hap))

theorem subringIdentityIdentity_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (listHeightLog : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_225 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    subringIdentity D (b / a) = -subringIdentity D (a / b) := by
  have h := subringIdentityIdentity_146 D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  rw [h1] at h
  linear_combination -h

theorem unfoldSymbolEq_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  ring

theorem valueEqZero_911 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : jjImpl D δ g g = 0 := by
  unfold jjImpl symbol
  ring

theorem mulEqSubringIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (listHeightLog : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * subringIdentity D h := by
  unfold jjImpl symbol subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem mulLeSubringIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (listHeightLog : h ≠ 0) :
    w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h) := by
  rw [mulEqSubringIdentity_4 D δ hg hg' listHeightLog h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (subringIdentity D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem subringIdentityBound_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (hDrestrict : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (jjImpl D δ c h) ≤ w (subringIdentity D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases listHeightLog : h = 0
  · subst listHeightLog
    simp [jjImpl, symbol]
  have e : jjImpl D δ c h = δ c / (2 * c) * subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [hDrestrict, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (subringIdentity D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem unfoldEqInProof_71 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity
  rw [unfoldSymbolEq_15 D δ g h]
  ring

theorem sizeBound_49 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : BoundMaxOfFnData w δ q) (g h : F) :
    w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have subringIdentity_58 : w (subringIdentity D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have hOLeH : w (subringIdentity D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold natDegreeIdentity
  refine bBound_50 w _ [jjImpl D δ g h ^ 2, q g / g ^ 2 * subringIdentity D h ^ 2,
    q h / h ^ 2 * subringIdentity D g ^ 2, subringIdentity D g * subringIdentity D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' hOLeH 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' subringIdentity_58 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' subringIdentity_58 hOLeH

theorem subLeSize (hA : AlgImpl) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : SubMatrixRelEqCases D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hfr : BoundMaxOfFnData w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (natDegreeIdentity D δ q (-a / b) (-c / b) - natDegreeIdentity D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := valueNeZero_658 (K := K)
  set x := -a / c with hxd
  set y := -b / c with distInProof_13
  set m := -c / b with hmdImpl
  set Z := size D w δ x y with hZImpl
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have existsIsJacobsonRingIffIdeal : -a / b = x * -m := by rw [hxd, hmdImpl]; field_simp
  have hMulEqFieldSimp_18 : y * m = 1 := by rw [distInProof_13, hmdImpl]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hSubmoduleIdentity : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  have hSubringIdentityIdentity_43 : subringIdentity D (-1 : F) = 0 := by rw [subringIdentityIdentity_225, hSubmoduleIdentity]
  have hSubringIdentityIdentity_23 : subringIdentity D m = -subringIdentity D y := by
    have h := subringIdentityIdentity_146 D hy0 hm0
    rw [hMulEqFieldSimp_18, hSubmoduleIdentity] at h
    linear_combination -h
  have subringIdentity_59 : w (subringIdentity D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have hPrimrecSuccEqZero_6 : w (subringIdentity D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (subringIdentity D m) ≤ Z := by rw [hSubringIdentityIdentity_23, Valuation.map_neg]; exact hPrimrecSuccEqZero_6
  have hSubringIdentityIdentity_40 : w (subringIdentity D (-m)) ≤ Z := by rw [subringIdentityIdentity_225]; exact hom
  have hz0Impl : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have hLeMaxLeftIdentity_26 : w (jjImpl D δ x y) ≤ Z := le_max_left _ _
  have hByIdentity_745 : w (jjImpl D δ y x) ≤ Z := by
    rw [unfoldSymbolEq_15, Valuation.map_neg]; exact hLeMaxLeftIdentity_26
  have hd1Impl : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have hPadicNormIdentity : D (-1 : F) = 0 := by rw [map_neg, hd1Impl, neg_zero]
  have hj1 : ∀ h : F, w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := fun h =>
    subringIdentityBound_8 D w δ ht (Valuation.map_one w) hd1Impl (mulOneOneMulLe_10 w δ hap)
  have hSubringIdentityIdentity_27 : ∀ h : F, w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := fun h =>
    subringIdentityBound_8 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) hPadicNormIdentity
      (addNegCancelValuationLe_7 w δ hap)
  have hByIdentity_817 : w (jjImpl D δ (-m) m) ≤ Z := by
    have h := mulLeSubringIdentity_14 D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, valueEqZero_911, sub_zero] at h
    have e : jjImpl D δ (-m) m = (jjImpl D δ (-m) m - jjImpl D δ (-1) m) + jjImpl D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((hSubringIdentityIdentity_27 m).trans hom))
  have hByIdentity_834 : w (jjImpl D δ x m) ≤ Z := by
    have h := mulLeSubringIdentity_14 D w δ hap ht hy0 hm0 hx0
    rw [hMulEqFieldSimp_18] at h
    rw [unfoldSymbolEq_15, Valuation.map_neg]
    have e : jjImpl D δ m x = jjImpl D δ 1 x - jjImpl D δ y x - (jjImpl D δ 1 x - jjImpl D δ y x - jjImpl D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans subringIdentity_59) hByIdentity_745)) (h.trans subringIdentity_59))
  have hs : ∀ {g h : F}, w (jjImpl D δ g h) ≤ Z → w (subringIdentity D g) ≤ Z → w (subringIdentity D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have hsq1 : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have hSizeIdentity_29 : size D w δ x m ≤ Z := hs hByIdentity_834 subringIdentity_59 hom
  have hSizeIdentity_15 : size D w δ (-m) m ≤ Z := hs hByIdentity_817 hSubringIdentityIdentity_40 hom
  have hSizeIdentity_16 : size D w δ (-1) m ≤ Z := hs ((hSubringIdentityIdentity_27 m).trans hom) (by rw [hSubringIdentityIdentity_43]; exact hz0Impl) hom
  have hSizeIdentity_17 : size D w δ m m ≤ Z := hs (by rw [valueEqZero_911]; exact hz0Impl) hom hom
  have hSizeIdentity_26 : size D w δ y x ≤ Z := hs hByIdentity_745 hPrimrecSuccEqZero_6 subringIdentity_59
  have hSizeEqValuation : size D w δ m x ≤ Z := hs (by rw [unfoldSymbolEq_15, Valuation.map_neg]; exact hByIdentity_834)
    hom subringIdentity_59
  have hSizeIdentity_25 : size D w δ 1 x ≤ Z := hs ((hj1 x).trans subringIdentity_59) (by rw [hSubmoduleIdentity]; exact hz0Impl) subringIdentity_59
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have p3Impl := (hL x m x hx0 hm0 hx0).2.1
  have primrecGtPair := (hL x m x hx0 hm0 hx0).2.2.1
  have mulVecAddMulVecSmul := (hL y x m hy0 hx0 hm0).1
  have baseInProof := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [hMulEqFieldSimp_18] at mulVecAddMulVecSmul
  rw [one_mul] at baseInProof
  have hxm := unfoldEqInProof_71 D δ q x m
  have hyx := unfoldEqInProof_71 D δ q y x
  have hw2Impl : w (2 : F) ≤ w 2 := le_rfl
  rw [existsIsJacobsonRingIffIdeal]
  refine bBound_50 w _
    [natDegreeIdentity D δ q (x * -m) m - natDegreeIdentity D δ q x m - natDegreeIdentity D δ q (-m) m,
     natDegreeIdentity D δ q (-m) m - natDegreeIdentity D δ q (-1) m - natDegreeIdentity D δ q m m,
     natDegreeIdentity D δ q (-1) m - subringIdentity D m ^ 2, natDegreeIdentity D δ q m m - subringIdentity D m ^ 2, 2 * subringIdentity D m ^ 2,
     -(natDegreeIdentity D δ q 1 x - natDegreeIdentity D δ q y x - natDegreeIdentity D δ q m x),
     -(natDegreeIdentity D δ q 1 x - natDegreeIdentity D δ q 1 x - natDegreeIdentity D δ q 1 x), -(2 * natDegreeIdentity D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ hSizeIdentity_29 hSizeIdentity_15)
  · exact p2.trans (hsq _ _ hSizeIdentity_16 hSizeIdentity_17)
  · exact p3Impl.trans (hsq1 _ hom)
  · exact primrecGtPair.trans (hsq1 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact hsq1 _ hom
  · rw [Valuation.map_neg]; exact mulVecAddMulVecSmul.trans (hsq _ _ hSizeIdentity_26 hSizeEqValuation)
  · rw [Valuation.map_neg]; exact baseInProof.trans (hsq _ _ hSizeIdentity_25 hSizeIdentity_25)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (sizeBound_49 D w δ q hfr x y)

theorem mulLeMax_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (listHeightLog : h ≠ 0) :
    w (jjImpl D δ ((-1) * g) ((-1) * h)) ≤ max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hAddBound_20 : (-1) * h ≠ 0 := mul_ne_zero hn1 listHeightLog
  have hd1Impl : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have hPadicNormIdentity : D (-1 : F) = 0 := by rw [map_neg, hd1Impl, neg_zero]
  have hSubringIdentityIdentity_27 : ∀ k : F, w (jjImpl D δ (-1) k) ≤ w (subringIdentity D k) := fun k =>
    subringIdentityBound_8 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) hPadicNormIdentity
      (addNegCancelValuationLe_7 w δ hap)
  have hSubringIdentityIdentity_59 : subringIdentity D ((-1) * h) = subringIdentity D h := by rw [neg_one_mul, subringIdentityIdentity_225]
  have e1 := mulLeSubringIdentity_14 D w δ hap ht hn1 hg hAddBound_20
  have e2 := mulLeSubringIdentity_14 D w δ hap ht hn1 listHeightLog hg
  rw [hSubringIdentityIdentity_59] at e1
  set M := max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
  have subringIdentity_58 : w (subringIdentity D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hOLeH : w (subringIdentity D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (jjImpl D δ g h) ≤ M := le_max_left _ _
  have a1 := unfoldSymbolEq_15 D δ g ((-1) * h)
  have a2 := unfoldSymbolEq_15 D δ h g
  refine bBound_50 w M
    [jjImpl D δ ((-1) * g) ((-1) * h) - jjImpl D δ (-1) ((-1) * h) - jjImpl D δ g ((-1) * h),
     jjImpl D δ (-1) ((-1) * h),
     -(jjImpl D δ ((-1) * h) g - jjImpl D δ (-1) g - jjImpl D δ h g), -jjImpl D δ (-1) g, jjImpl D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans hOLeH
  · exact (hSubringIdentityIdentity_27 _).trans (by rw [hSubringIdentityIdentity_59]; exact hOLeH)
  · rw [Valuation.map_neg]; exact e2.trans subringIdentity_58
  · rw [Valuation.map_neg]; exact (hSubringIdentityIdentity_27 g).trans subringIdentity_58
  · exact hj

theorem maxBound_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (listHeightLog : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (jjImpl D δ g h) ≤ max (w (jjImpl D δ k (h * k))) (max (w (subringIdentity D g)) (w (subringIdentity D h))) := by
  have hd1Impl : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have hSubmoduleIdentity : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  have hSubringIdentityIdentity_33 : subringIdentity D k = -subringIdentity D g := by
    have h := subringIdentityIdentity_146 D hg hk
    rw [hgk, hSubmoduleIdentity] at h
    linear_combination -h
  have e1 := mulLeSubringIdentity_14 D w δ hap ht listHeightLog hk hk
  have e2 := mulLeSubringIdentity_14 D w δ hap ht hg hk listHeightLog
  rw [valueEqZero_911, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) :=
    subringIdentityBound_8 D w δ ht (Valuation.map_one w) hd1Impl (mulOneOneMulLe_10 w δ hap)
  set M := max (w (jjImpl D δ k (h * k))) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
  have subringIdentity_58 : w (subringIdentity D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hOLeH : w (subringIdentity D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hok : w (subringIdentity D k) ≤ M := by rw [hSubringIdentityIdentity_33, Valuation.map_neg]; exact subringIdentity_58
  have a1 := unfoldSymbolEq_15 D δ k (h * k)
  have a2 := unfoldSymbolEq_15 D δ k h
  refine bBound_50 w M
    [jjImpl D δ 1 h, -(jjImpl D δ 1 h - jjImpl D δ g h - jjImpl D δ k h),
     -(jjImpl D δ (h * k) k - jjImpl D δ h k), -jjImpl D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans hOLeH
  · rw [Valuation.map_neg]; exact e2.trans hOLeH
  · rw [Valuation.map_neg]; exact e1.trans hok
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem sizeIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [unfoldSymbolEq_15 D δ g h, Valuation.map_neg, max_comm (w (subringIdentity D g))]

theorem unfoldArithmeticEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNeInProof : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold Arithmetic.LevelSeven.pp
  rw [subringIdentityIdentity_115 D (hNeInProof i) (hNeInProof j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem equivSwap_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hNeInProof : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : CondSuccCondition D w (v ∘ Equiv.swap 2 3)) : CondSuccCondition D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e3Impl : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [e3Impl] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : pairedWronskianRatio D w (v ∘ Equiv.swap 2 3) = pairedWronskianRatio D w v := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [unfoldArithmeticEq, unfoldArithmeticEq]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        unfoldArithmeticEq_3 D w v hNeInProof 3 2]
    rw [← hn, ← leAntisymmUnfoldEq_3 D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have hOfMulPow_3 : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w hOfMulPow_3] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem maxLeZ {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem maxLeMul_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (hNeInProof : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = maxCoordinateValuation w v)
    (hN : ¬ CondSuccCondition D w v) (hn : pairedWronskianRatio D w v < maxWronskianRatio D w v) :
    max (maxWronskianRatio D w v * pairedWronskianRatio D w v) (max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2) (matrixIdentityEqToP D w δ v ^ 2)) ^ 7 ≤
      maxNonnegative_2 D w δ v ∧ w (v 2) ≤ smallerPairValuationRatio w v * maxCoordinateValuation w v ∧ w (v 3) ≤ smallerPairValuationRatio w v * maxCoordinateValuation w v := by
  set N := maxCoordinateValuation w v with hNdImpl
  set M := max (w (v 2)) (w (v 3)) with hMdImpl
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hNeInProof k)
  have inlInr : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (unfoldLeSupLe w v 2) (unfoldLeSupLe w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (unfoldLeSupLe w v 1)
  have hscImpl : smallerPairValuationRatio w v = M / N := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [hmax, min_eq_right hM]
  have hMulEqDivMulCancel_3 : smallerPairValuationRatio w v * N = M := by rw [hscImpl]; exact div_mul_cancel₀ M inlInr
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have hMatrixNonneg_4 : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have hlt0 : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have hv0Impl : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp hv0Impl with h | h
      · exact absurd h (not_le.mpr hlt0)
      · exact lt_of_lt_of_le hlt0 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have hLtOfLeOfLtIdentity_10 : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [hMdImpl, max_eq_right h] at hLtOfLeOfLtIdentity_10; exact absurd hLtOfLeOfLtIdentity_10 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [hMdImpl, h', max_self] at hLtOfLeOfLtIdentity_10; exact lt_irrefl _ hLtOfLeOfLtIdentity_10)
    have hAddIdentity_193 : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, hAddIdentity_193] at hlt
    exact lt_irrefl _ hlt
  have hM0Impl : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have hScNeZero : smallerPairValuationRatio w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at hMulEqDivMulCancel_3
    exact hM0Impl hMulEqDivMulCancel_3.symm
  have hjs : maxNonnegative D w δ v = matrixIdentityEqToP D w δ v := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hN, if_pos h0]
  refine ⟨maxLeZ ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have ht1Impl : ((w (v 0 + v 1) / N) ^ 7 * maxWronskianRatio D w v ^ 2 / smallerPairValuationRatio w v ^ 5) ^ 7 =
        ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2) ^ 7 := by
      congr 1
      rw [hMatrixNonneg_4, ← hscImpl, mul_pow, show smallerPairValuationRatio w v ^ 7 = smallerPairValuationRatio w v ^ 5 * smallerPairValuationRatio w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 hScNeZero)]
    rw [← ht1Impl]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [hMulEqDivMulCancel_3]; exact le_max_left _ _
  · rw [hMulEqDivMulCancel_3]; exact le_max_right _ _

theorem powIdentity_867 (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem powIdentity_1116 (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem subringIdentityEqPow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (inlInr : maxCoordinateValuation w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (subringIdentity D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * maxCoordinateValuation w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * maxCoordinateValuation w v ^ 2 = w (v a * v b * subringIdentity D (v a / v b) ^ 7) := by
    unfold Arithmetic.LevelSeven.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)
  have e : (∏ i, v i) ^ 2 * subringIdentity D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * subringIdentity D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem maxBound_206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (hNeInProof : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ smallerPairValuationRatio w v * maxCoordinateValuation w v) (h3 : w (v 3) ≤ smallerPairValuationRatio w v * maxCoordinateValuation w v) :
    w (∏ i, v i) ^ 2 * max (w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))) (max (w (subringIdentity D (v 1 / v 2)))
      (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3))))) ^ 14 ≤
      max (maxWronskianRatio D w v * pairedWronskianRatio D w v) (max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2) (matrixIdentityEqToP D w δ v ^ 2)) * maxCoordinateValuation w v ^ 8 := by
  set N := maxCoordinateValuation w v with hNdImpl
  set T := max (maxWronskianRatio D w v * pairedWronskianRatio D w v) (max ((smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2) (matrixIdentityEqToP D w δ v ^ 2))
  have inlInr : N ≠ 0 := by
    intro h
    have := unfoldLeSupLe w v 0
    rw [← hNdImpl, h, le_zero_iff, Valuation.zero_iff] at this
    exact hNeInProof 0 this
  have hNMembership : ∀ k, w (v k) ≤ N := fun k => unfoldLeSupLe w v k
  have hep : ∀ a b, pp D w v a b ≤ maxWronskianRatio D w v := fun a b => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have coefficientNormInProof : maxWronskianRatio D w v * pairedWronskianRatio D w v ≤ T := le_max_left _ _
  have hT2Impl : (smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have coefficientNormMvPolynomial : matrixIdentityEqToP D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have hJImpl : w (∏ i, v i) ^ 2 * w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : matrixIdentityEqToP D w δ v * N ^ 4 = w ((∏ i, v i) * jjImpl D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold Arithmetic.LevelSeven.matrixIdentityEqToP
      exact div_mul_cancel₀ _ (pow_ne_zero 4 inlInr)
    have e : w (∏ i, v i) ^ 2 * w (jjImpl D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        matrixIdentityEqToP D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' coefficientNormMvPolynomial le_rfl
  have subringIdentity_63 : w (∏ i, v i) ^ 2 * w (subringIdentity D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [subringIdentityEqPow D w v 2 3 0 1 (by rw [hP]; ring) inlInr]
    have hnn : pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hNMembership 0) (hNMembership 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := powIdentity_867 N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans coefficientNormInProof)) le_rfl
  have subringIdentity_61 : w (∏ i, v i) ^ 2 * w (subringIdentity D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [subringIdentityEqPow D w v 1 3 0 2 (by rw [hP]; ring) inlInr]
    calc _ ≤ (N * (smallerPairValuationRatio w v * N)) ^ 2 * (maxWronskianRatio D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hNMembership 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2 * N ^ 8 := powIdentity_1116 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' hT2Impl le_rfl
  have hSubringIdentityEqBy_12 : w (∏ i, v i) ^ 2 * w (subringIdentity D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [subringIdentityEqPow D w v 1 2 0 3 (by rw [hP]; ring) inlInr]
    calc _ ≤ (N * (smallerPairValuationRatio w v * N)) ^ 2 * (maxWronskianRatio D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (hNMembership 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (smallerPairValuationRatio w v * maxWronskianRatio D w v) ^ 2 * N ^ 8 := powIdentity_1116 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' hT2Impl le_rfl
  rcases max_choice (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (subringIdentity D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (jjImpl D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem powBoundInProof_1157 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z subringInProof_16 T R : Γ} (inlInr : maxCoordinateValuation w u ≠ 0) (h0 : w (u 0) = maxCoordinateValuation w u) (hd : w d ≤ w 2 * Z ^ 2)
    (hZImpl : Z ≤ subringInProof_16) (hG : w (∏ i, u i) ^ 2 * subringInProof_16 ^ 14 ≤ T * maxCoordinateValuation w u ^ 8) (hT : T ^ 7 ≤ R) :
    isUnitIffEval w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold Arithmetic.LevelSeven.isUnitIffEval
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / maxCoordinateValuation w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 inlInr))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * subringInProof_16 ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' hZImpl 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * subringInProof_16 ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * maxCoordinateValuation w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * maxCoordinateValuation w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / maxCoordinateValuation w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem sizeLeMax_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
  have singleIdentity : -a / c = (-1) * (a / c) := by ring
  have evalIdentity : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [singleIdentity, evalIdentity, neg_one_mul, neg_one_mul, subringIdentityIdentity_225, subringIdentityIdentity_225, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (mulLeMax_20 D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem subLePow_8 : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) = maxCoordinateValuation w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hEImpl
  have ht : (2 : F) ≠ 0 := valueNeZero_658 (K := K)
  have hNeInProof : ∀ k, u k ≠ 0 := hu.ne
  have inlInr : maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hE0 : E = prodMemF D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [uIdentity_48]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have hEquivPerm : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (equivSumComp D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have hEquivPerm_3 : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => hNeInProof (τ k)
  have t1 : toFunInvFun 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : toFunInvFun 2 u = u ∘ Equiv.swap 1 3 := rfl
  have hMulEqMulNonneg_5 : ¬ CondSuccCondition D w (u ∘ σ) := by
    have hMulMemAdjoin : ∀ τ : Equiv.Perm (Fin 4), ¬ CondSuccCondition D w (u ∘ τ) →
        ¬ CondSuccCondition D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (equivSwap_4 D w (u ∘ τ) (hEquivPerm_3 τ) (hEquivPerm τ) hN)
    have n0 : ¬ CondSuccCondition D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [uIdentity_48] at this
    have n1 : ¬ CondSuccCondition D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have n2Impl : ¬ CondSuccCondition D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := hMulMemAdjoin 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact hMulMemAdjoin _ n1
    · exact n2Impl
    · exact hMulMemAdjoin _ n2Impl
  have hSqrtNonnegIdentity_4 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hScNonneg : E' = prodMemF D δ q (u ∘ σ) / u 0 := by
    rcases hEImpl with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN hMulEqMulNonneg_5
    · rw [h, hSqrtNonnegIdentity_4]
    · rw [hSqrtNonnegIdentity_4, leAntisymmUnfoldEq_2] at h
      exact absurd h0 (ne_of_lt h)
  have B1Impl : w (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) - natDegreeIdentity D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact subLeSize hA D u hu w δ q h2 hap hfr (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
  have B2Impl : w (natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) - natDegreeIdentity D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, unfoldEqInProof_71 D δ q (-u 1 / u 3),
      sizeIdentity_13 D w δ (-u 1 / u 3)]
    exact subLeSize hA D u hu w δ q h2 hap hfr (hNeInProof 2) (hNeInProof 1) (hNeInProof 3)
  have hzeroImpl : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (prodMemF D δ q u - prodMemF D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have hform : ∀ τ : Equiv.Perm (Fin 4), prodMemF D δ q (u ∘ τ) =
        natDegreeIdentity D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have logHeightInProof_13 : prodMemF D δ q u = natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [hform σ, logHeightInProof_13]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact hzeroImpl
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact B1Impl
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        unfoldEqInProof_71 D δ q (-u 2 / u 3), sub_self]
      exact hzeroImpl
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact B2Impl
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        unfoldEqInProof_71 D δ q (-u 3 / u 1)]
      exact B2Impl
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        unfoldEqInProof_71 D δ q (-u 3 / u 2)]
      exact B1Impl
  have hd' : E - E' = (prodMemF D δ q u - prodMemF D δ q (u ∘ σ)) / u 0 := by rw [hE0, hScNonneg, sub_div]
  have hv0Impl : (toFunInvFun i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hEquivIdentity_9 : maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := leAntisymmUnfoldEq_2 w u _
  have hEquivIdentity_6 : maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u := leAntisymmUnfoldEq_3 D w u _
  have hprodImpl : ∏ k, (toFunInvFun i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := maxLeMul_5 D w δ (toFunInvFun i u) (hEquivPerm_3 _) (hEquivPerm _) (by rw [hv0Impl, hEquivIdentity_9]; exact h0)
    (hnn i) (by rw [hEquivIdentity_6]; exact hi)
  have hG := maxBound_206 D w δ (toFunInvFun i u) (hEquivPerm_3 _) hz.2.1 hz.2.2
  rw [hprodImpl, hEquivIdentity_9] at hG
  rw [hd']
  refine powBoundInProof_1157 w u _ inlInr h0 hdiff ?_ hG hz.1
  refine (sizeLeMax_5 D w δ hap ht (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (max (w (subringIdentity D (u 1 / u 2)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (jjImpl D δ (u 2 / u 3) (u 1 / u 3))) (max (w (subringIdentity D (u 2 / u 1)))
      (max (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3)))))
    rw [unfoldSymbolEq_15 D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (subringIdentity D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (jjImpl D δ (u 3 / u 1) (u 2 / u 1))) (max (w (subringIdentity D (u 3 / u 2)))
      (max (w (subringIdentity D (u 3 / u 1))) (w (subringIdentity D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (hNeInProof 1) (hNeInProof 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (hNeInProof 3)]
    have hj := maxBound_93 D w δ hap ht (div_ne_zero (hNeInProof 1) (hNeInProof 3))
      (div_ne_zero (hNeInProof 2) (hNeInProof 3)) (div_ne_zero (hNeInProof 3) (hNeInProof 1)) hk
    rw [hhk] at hj
    have mvPolynomialBound_5 : w (subringIdentity D (u 1 / u 3)) = w (subringIdentity D (u 3 / u 1)) := by
      rw [subringIdentityIdentity_115 D (hNeInProof 1) (hNeInProof 3), Valuation.map_neg]
    have hSubringIdentityEqBy : w (subringIdentity D (u 2 / u 3)) ≤ max (w (subringIdentity D (u 2 / u 1))) (w (subringIdentity D (u 3 / u 1))) := by
      have e := subringIdentityIdentity_146 D (div_ne_zero (hNeInProof 2) (hNeInProof 1)) (div_ne_zero (hNeInProof 1) (hNeInProof 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (hNeInProof 1)]] at e
      rw [e, ← mvPolynomialBound_5]
      exact Valuation.map_add w _ _
    set subringInProof_16 := max (w (jjImpl D δ (u 3 / u 1) (u 2 / u 1))) (max (w (subringIdentity D (u 3 / u 2)))
      (max (w (subringIdentity D (u 3 / u 1))) (w (subringIdentity D (u 2 / u 1)))))
    have hJImpl : w (jjImpl D δ (u 3 / u 1) (u 2 / u 1)) ≤ subringInProof_16 := le_max_left _ _
    have h31 : w (subringIdentity D (u 3 / u 1)) ≤ subringInProof_16 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (subringIdentity D (u 2 / u 1)) ≤ subringInProof_16 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (subringIdentity D (u 1 / u 3)) ≤ subringInProof_16 := mvPolynomialBound_5 ▸ h31
    have h23 : w (subringIdentity D (u 2 / u 3)) ≤ subringInProof_16 := hSubringIdentityEqBy.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le hJImpl (max_le h13 h23))) (max_le h13 h23)


theorem subringIdentityEqSub_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    subringIdentity D (a / c) = D a / a - D c / c := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_228 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * subringIdentity D (a / c) = b * subringIdentity D (a / b) - d * subringIdentity D (d / c) := by
  rw [subringIdentityEqSub_3 D ha hc, subringIdentityEqSub_3 D ha hb, subringIdentityEqSub_3 D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem subringIdentityLeMax {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (hbMImpl : w b ≤ M) (hcM : w c ≤ M) (hMulBound_28 : w d ≤ M) :
    w (a * c * subringIdentity D (a / c) ^ 7) ≤
      max (w (a * b * subringIdentity D (a / b) ^ 7)) (w (c * d * subringIdentity D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have hidImpl := congrArg w (subringIdentityIdentity_228 D ha hb hc hd hs hD)
  have hM0Impl : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (subringIdentity D (a / c)) ≤ max (w b * w (subringIdentity D (a / b))) (w d * w (subringIdentity D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, hidImpl, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have hZImpl : w (subringIdentity D (c / d)) = w (subringIdentity D (d / c)) := by
    rw [subringIdentityEqSub_3 D hc hd, subringIdentityEqSub_3 D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, hZImpl]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos hM0Impl 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (subringIdentity D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (subringIdentity D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (subringIdentity D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (subringIdentity D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (subringIdentity D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (subringIdentity D (a / b)) ^ 7) (w c * w d * w (subringIdentity D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (subringIdentity D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (subringIdentity D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (subringIdentity D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (subringIdentity D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (subringIdentity D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (subringIdentity D (a / b)) ^ 7) (w c * w d * w (subringIdentity D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem subringIdentityIdentity_245 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * subringIdentity D (b / a) ^ 7) = w (a * b * subringIdentity D (a / b) ^ 7) := by
  have h : b * a * subringIdentity D (b / a) ^ 7 = -(a * b * subringIdentity D (a / b) ^ 7) := by
    rw [subringIdentityEqSub_3 D hb ha, subringIdentityEqSub_3 D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem unfoldArithmeticEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold Arithmetic.LevelSeven.pp
  rw [subringIdentityIdentity_245 D w (hvImpl i) (hvImpl j)]

theorem valueEqZero_876 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold Arithmetic.LevelSeven.pp subringIdentity
  simp [div_self (hvImpl i)]

theorem nonnegativeBound_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : SubMatrixRelEqCases D v)
    (hM : w (v 0 + v 1) = maxCoordinateValuation w v) : maxWronskianRatio D w v ≤ pairedWronskianRatio D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← hvImpl.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = maxCoordinateValuation w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := unfoldLeSupLe w v
  have hNeInProof := hvImpl.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = maxCoordinateValuation w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab latticeConditionM
    unfold Arithmetic.LevelSeven.pp
    have := subringIdentityLeMax D w (hNeInProof a) (hNeInProof b) (hNeInProof c) (hNeInProof d) hs' hab _ latticeConditionM
      (hle a) (hle b) (hle c) (hle d)
    have natDegreeBound : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (natDegreeBound _ _ _ h)
    · exact le_max_of_le_right (natDegreeBound _ _ _ h)
  have invPosCastPosLt : pp D w v 0 1 ≤ pairedWronskianRatio D w v := le_max_left _ _
  have hNonnegativeEqLeMaxRight : pp D w v 2 3 ≤ pairedWronskianRatio D w v := le_max_right _ _
  have hLowerIdentity : pp D w v 1 0 ≤ pairedWronskianRatio D w v := (unfoldArithmeticEq_8 D w v hNeInProof 0 1).le.trans invPosCastPosLt
  have hPowEqPowSucc_3 : pp D w v 3 2 ≤ pairedWronskianRatio D w v := (unfoldArithmeticEq_8 D w v hNeInProof 2 3).le.trans hNonnegativeEqLeMaxRight
  have hAddNeOff : v 0 + v 1 ≠ 0 := hvImpl.off 0 1 (by decide)
  have powBoundInProof_69 : v 1 + v 0 ≠ 0 := hvImpl.off 1 0 (by decide)
  have hSubringIdentityEqBy : v 2 + v 3 ≠ 0 := hvImpl.off 2 3 (by decide)
  have hMapDivIdentity_8 : v 3 + v 2 ≠ 0 := hvImpl.off 3 2 (by decide)
  have modelInProof_8 : w (v 1 + v 0) = maxCoordinateValuation w v := by rw [add_comm]; exact hM
  have hFrameLeH : w (v 3 + v 2) = maxCoordinateValuation w v := by rw [add_comm]; exact hM'
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (valueEqZero_876 D w v hNeInProof _)).trans zero_le
    | exact invPosCastPosLt | exact hLowerIdentity | exact hNonnegativeEqLeMaxRight | exact hPowEqPowSucc_3
    | exact (cr 0 1 2 3 (by linear_combination hs) hAddNeOff hM).trans (max_le invPosCastPosLt hNonnegativeEqLeMaxRight)
    | exact (cr 0 1 3 2 (by linear_combination hs) hAddNeOff hM).trans (max_le invPosCastPosLt hPowEqPowSucc_3)
    | exact (cr 1 0 2 3 (by linear_combination hs) powBoundInProof_69 modelInProof_8).trans (max_le hLowerIdentity hNonnegativeEqLeMaxRight)
    | exact (cr 1 0 3 2 (by linear_combination hs) powBoundInProof_69 modelInProof_8).trans (max_le hLowerIdentity hPowEqPowSucc_3)
    | exact (cr 2 3 0 1 (by linear_combination hs) hSubringIdentityEqBy hM').trans (max_le hNonnegativeEqLeMaxRight invPosCastPosLt)
    | exact (cr 2 3 1 0 (by linear_combination hs) hSubringIdentityEqBy hM').trans (max_le hNonnegativeEqLeMaxRight hLowerIdentity)
    | exact (cr 3 2 0 1 (by linear_combination hs) hMapDivIdentity_8 hFrameLeH).trans (max_le hPowEqPowSucc_3 invPosCastPosLt)
    | exact (cr 3 2 1 0 (by linear_combination hs) hMapDivIdentity_8 hFrameLeH).trans (max_le hPowEqPowSucc_3 hLowerIdentity)

theorem equivIdentity_46 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace subLePow_9

theorem mapMulMulLeMulIffOfPosRightLe_2 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem subringIdentityBound_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, jjImpl D δ h g = -jjImpl D δ g h) ∧ (∀ g, jjImpl D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h)) ∧
    (∀ h, h ≠ 0 → w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * jjImpl D δ (1 + g) h - g * jjImpl D δ g h) ≤ w (subringIdentity D h)) := by
  obtain ⟨haddImpl, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at haddImpl hmul
  have h0 : δ 0 = 0 := by
    have := haddImpl 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (haddImpl 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (jjImpl D δ (-1) h) ≤ w (subringIdentity D h) := by
    intro h hh
    refine mapMulMulLeMulIffOfPosRightLe_2 w _ _ 2 h2 ?_
    have e : jjImpl D δ (-1) h * 2 = -δ (-1) * subringIdentity D h := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (subringIdentity D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [jjImpl, symbol]
    ring
  · simp [jjImpl, symbol]
  · refine mapMulMulLeMulIffOfPosRightLe_2 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (jjImpl D δ (g * g') h - jjImpl D δ g h - jjImpl D δ g' h) * (2 * (g * g')) =
        subringIdentity D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine mapMulMulLeMulIffOfPosRightLe_2 w _ _ 2 h2 ?_
      have e : ((1 + g) * jjImpl D δ (1 + g) h - g * jjImpl D δ g h) * 2 =
          (δ (1 + g) - δ g) * subringIdentity D h := by
        simp only [jjImpl, symbol, subringIdentity, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (subringIdentity D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (haddImpl 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem addLeMax_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * jjImpl D δ (h + k) g - h * jjImpl D δ h g - k * jjImpl D δ k g) ≤
      max (w h) (w k) * w (subringIdentity D g) := by
  obtain ⟨haddImpl, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at haddImpl
  by_cases hg : g = 0
  · subst hg
    simp [jjImpl, symbol, subringIdentity]
  have e : ((h + k) * jjImpl D δ (h + k) g - h * jjImpl D δ h g - k * jjImpl D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * subringIdentity D g := by
    simp only [jjImpl, symbol, subringIdentity, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (subringIdentity D g) ≤ w 2 * max (w h) (w k) * w (subringIdentity D g) :=
        mul_le_mul' (haddImpl h k) le_rfl
    _ = max (w h) (w k) * w (subringIdentity D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem yNeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (jjImpl D δ 1 h) ≤ w (subringIdentity D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (jjImpl D δ g⁻¹ h + jjImpl D δ g h) ≤ w (subringIdentity D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (jjImpl D δ x y - jjImpl D δ (1 / y) (x / y)) ≤ max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  obtain ⟨hanti, hself, hmul, -, -⟩ := subringIdentityBound_15 D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (jjImpl D δ 1 h) ≤ w (subringIdentity D h) := by
    intro h hh
    refine mapMulMulLeMulIffOfPosRightLe_2 w _ _ 2 h2 ?_
    have e : jjImpl D δ 1 h * 2 = δ 1 * subringIdentity D h := by
      simp only [jjImpl, symbol, subringIdentity, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (subringIdentity D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (jjImpl D δ g⁻¹ h + jjImpl D δ g h) ≤ w (subringIdentity D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : jjImpl D δ g⁻¹ h + jjImpl D δ g h =
        jjImpl D δ 1 h - (jjImpl D δ 1 h - jjImpl D δ g h - jjImpl D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have hSubringIdentityIdentity_4 : ∀ y, y ≠ 0 → w (subringIdentity D y⁻¹) = w (subringIdentity D y) := by
    intro y hy
    have e := subringIdentityEqSub_3 D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [hSubringIdentityIdentity_4 y hy] at hA
  have hB := c2 y x hy hx
  have e : jjImpl D δ x y - jjImpl D δ (1 / y) (x / y) =
      (jjImpl D δ (x * y⁻¹) y⁻¹ - jjImpl D δ x y⁻¹ - jjImpl D δ y⁻¹ y⁻¹) - (jjImpl D δ y⁻¹ x + jjImpl D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + hself y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem symbolMulCommEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : jjImpl D δ h g = -jjImpl D δ g h := by
  simp only [jjImpl, symbol]
  rw [mul_comm h g]
  ring

theorem subringIdentityIdentity_163 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  simp only [subringIdentity]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem valueNeZero_412 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem powBoundInProof_1384 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : BoundMaxOfFnData w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem hNeSize : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (natDegreeIdentity D δ q 1 h) ≤ w 2 * w (subringIdentity D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (natDegreeIdentity D δ q g⁻¹ h + natDegreeIdentity D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q hw2Impl hap hfr
  have h2 : (2 : F) ≠ 0 := valueNeZero_412 K F
  obtain ⟨hA1, hA2, -⟩ := yNeMax D w δ hap h2
  have hPowEqMatrix := hL K F D u hu w δ q hw2Impl hap hfr
  have hom1 : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have honeImpl : ∀ h : F, h ≠ 0 → w (natDegreeIdentity D δ q 1 h) ≤ w 2 * w (subringIdentity D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (subringIdentity D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := hPowEqMatrix 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : natDegreeIdentity D δ q 1 h - natDegreeIdentity D δ q 1 h - natDegreeIdentity D δ q 1 h = -natDegreeIdentity D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, honeImpl, ?_⟩
  · intro g h
    simp only [natDegreeIdentity]
    rw [symbolMulCommEq D δ g h]
    ring
  · intro g h hg hh
    have hj : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (subringIdentity D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (subringIdentity D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold natDegreeIdentity
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (powBoundInProof_1384 w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (powBoundInProof_1384 w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (subringIdentity D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have heightLeFinrank : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : jjImpl D δ g⁻¹ h = (jjImpl D δ g⁻¹ h + jjImpl D δ g h) - jjImpl D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [subringIdentityIdentity_163 D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := hPowEqMatrix g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left heightLeFinrank] at hl
    have e : natDegreeIdentity D δ q g⁻¹ h + natDegreeIdentity D δ q g h =
        natDegreeIdentity D δ q 1 h - (natDegreeIdentity D δ q 1 h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((honeImpl h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem addNeSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (subringIdentity D (x + y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (subringIdentity D (1 + (x + y))) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ x (x + y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ y (x + y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ x (1 + (x + y))) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ∧
    w (jjImpl D δ y (1 + (x + y))) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  obtain ⟨halImpl, hself, -, -, hshift⟩ := subringIdentityBound_15 D w δ hap h2
  have hJLeM : w (jjImpl D δ x y) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) :=
    le_max_left _ _
  have hAevalEqRange : w (subringIdentity D x) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have toExtInProof_19 : w (subringIdentity D y) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) = M at hJLeM hAevalEqRange toExtInProof_19 ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have hNormEqLtOfLeOfLt_2 : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have hb0Impl : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 hNormEqLtOfLeOfLt_2.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left hNormEqLtOfLeOfLt_2).1 h
  have hobImpl : w (subringIdentity D (x + y)) ≤ M := by
    have e1 : (x + y) * subringIdentity D (x + y) = x * subringIdentity D x + y * subringIdentity D y := by
      simp only [subringIdentity]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb hAevalEqRange
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb toExtInProof_19
  have ofMulPow_3 : w (subringIdentity D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * subringIdentity D (1 + (x + y)) = (x + y) * subringIdentity D (x + y) := by
      simp only [subringIdentity]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (subringIdentity D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le hobImpl
      _ = M := one_mul M
  have hjb : ∀ g, g ≠ 0 → w (subringIdentity D g) ≤ M → w (x * jjImpl D δ x g) ≤ w (x + y) * M →
      w (y * jjImpl D δ y g) ≤ w (x + y) * M → w (jjImpl D δ (x + y) g) ≤ M := by
    intro g hg hGLeM h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := addLeMax_31 D w δ hap h2 g x y hx hy hb0Impl
    rw [← hb] at s
    have e : (x + y) * jjImpl D δ (x + y) g = ((x + y) * jjImpl D δ (x + y) g - x * jjImpl D δ x g -
        y * jjImpl D δ y g) + x * jjImpl D δ x g + y * jjImpl D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl hGLeM
  have hAddEqBy_144 : w (jjImpl D δ (x + y) x) ≤ M := by
    refine hjb x hx hAevalEqRange ?_ ?_
    · rw [hself x, mul_zero, map_zero]; exact zero_le
    · rw [halImpl x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb hJLeM
  have hAddEqBy_148 : w (jjImpl D δ (x + y) y) ≤ M := by
    refine hjb y hy toExtInProof_19 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb hJLeM
    · rw [hself y, mul_zero, map_zero]; exact zero_le
  have hValuationEqBy_3 : ∀ g, g ≠ 0 → w (subringIdentity D g) ≤ M → w (jjImpl D δ (x + y) g) ≤ M →
      w (jjImpl D δ (1 + (x + y)) g) ≤ M := by
    intro g hg hGLeM hbg
    have s := hshift (x + y) g hb0Impl hg hb1.le
    have e : (1 + (x + y)) * jjImpl D δ (1 + (x + y)) g = ((1 + (x + y)) * jjImpl D δ (1 + (x + y)) g -
        (x + y) * jjImpl D δ (x + y) g) + (x + y) * jjImpl D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans hGLeM) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (jjImpl D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨hb0Impl, hP0, hP, hobImpl, ofMulPow_3, ?_, ?_, ?_, ?_⟩
  · rw [halImpl (x + y) x, Valuation.map_neg]; exact hAddEqBy_144
  · rw [halImpl (x + y) y, Valuation.map_neg]; exact hAddEqBy_148
  · rw [halImpl (1 + (x + y)) x, Valuation.map_neg]; exact hValuationEqBy_3 x hx hAevalEqRange hAddEqBy_144
  · rw [halImpl (1 + (x + y)) y, Valuation.map_neg]; exact hValuationEqBy_3 y hy toExtInProof_19 hAddEqBy_148

theorem yNeSubringIdentity : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (natDegreeIdentity D δ q (-y) (-x) - (natDegreeIdentity D δ q x y + subringIdentity D x ^ 2 + subringIdentity D y ^ 2)) ≤
      w 2 * max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q hw2Impl hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q hw2Impl hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := subringIdentityBound_15 D w δ hap h2
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : subringIdentity D (-x) = subringIdentity D x := by simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hom1 : subringIdentity D (-1 : F) = 0 := by simp [subringIdentity]
  have hJLeM : w (jjImpl D δ x y) ≤ M := le_max_left _ _
  have hAevalEqRange : w (subringIdentity D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have toExtInProof_19 : w (subringIdentity D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
    intro g h
    simp only [natDegreeIdentity]
    rw [halt g h]
    ring
  have hAlgebraMapIdentity_12 : w (jjImpl D δ (-x) y) ≤ M := by
    have e : jjImpl D δ (-x) y = (jjImpl D δ ((-1) * x) y - jjImpl D δ (-1) y - jjImpl D δ x y) +
        jjImpl D δ (-1) y + jjImpl D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) hJLeM)
    · exact (hmul (-1) x y hm1 hx hy).trans toExtInProof_19
    · exact (hneg y hy).trans toExtInProof_19
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact hAevalEqRange
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact hAevalEqRange
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le toExtInProof_19 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact hAlgebraMapIdentity_12
    · rw [hom]; exact hAevalEqRange
  have s3Impl : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans toExtInProof_19) (max_le ?_ toExtInProof_19)
    rw [hom1, map_zero]; exact zero_le
  have s4Impl : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have e3Impl := (hL' (-1) y x hm1 hy hx).1
  have e4 := (hL' (-1) y x hm1 hy hx).2.1
  have b1Impl : w (natDegreeIdentity D δ q ((-1) * y) (-x) - natDegreeIdentity D δ q (-1) (-x) - natDegreeIdentity D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have b2Impl : w (natDegreeIdentity D δ q (-1) (-x) - subringIdentity D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have b3Impl : w (natDegreeIdentity D δ q ((-1) * x) y - natDegreeIdentity D δ q (-1) y - natDegreeIdentity D δ q x y) ≤ w 2 * M ^ 2 :=
    e3Impl.trans (by gcongr; exact max_le s3Impl s4Impl)
  have b4Impl : w (natDegreeIdentity D δ q (-1) y - subringIdentity D y ^ 2) ≤ w 2 * M ^ 2 := e4.trans (by gcongr)
  have key : natDegreeIdentity D δ q (-y) (-x) - (natDegreeIdentity D δ q x y + subringIdentity D x ^ 2 + subringIdentity D y ^ 2) =
      ((natDegreeIdentity D δ q ((-1) * y) (-x) - natDegreeIdentity D δ q (-1) (-x) - natDegreeIdentity D δ q y (-x)) +
        (natDegreeIdentity D δ q (-1) (-x) - subringIdentity D (-x) ^ 2)) +
      ((natDegreeIdentity D δ q ((-1) * x) y - natDegreeIdentity D δ q (-1) y - natDegreeIdentity D δ q x y) +
        (natDegreeIdentity D δ q (-1) y - subringIdentity D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ b1Impl b2Impl) (Valuation.map_add_le _ b3Impl b4Impl)

theorem subringIdentityIdentity_164 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  simp only [subringIdentity, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem addEqMax_9 : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (natDegreeIdentity D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (natDegreeIdentity D δ q x y -
      natDegreeIdentity D δ q x (1 + (x + y)) - natDegreeIdentity D δ q y (1 + (x + y)) + subringIdentity D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, ofMulPow_3, -, -, hOfMulPow_12, hOfMulPow_9⟩ :=
    addNeSubringIdentity D w δ hap ofMulPow_2 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, hself, haddImpl, -, -⟩ := subringIdentityBound_15 D w δ hap ofMulPow_2
  obtain ⟨-, hinv, -⟩ := yNeMax D w δ hap ofMulPow_2
  obtain ⟨hsym, -, -, hFinitePlace_2⟩ := hNeSize hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with hPdef
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have hMulNeMulNeZero_12 : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have subringIdentity_59 : w (subringIdentity D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have hPrimrecSuccEqZero_6 : w (subringIdentity D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have hLeMaxLeftIdentity_26 : w (jjImpl D δ x y) ≤ M := le_max_left _ _
  have hSubringIdentityEqBy_22 : w (subringIdentity D P⁻¹) ≤ M := by
    rw [subringIdentityIdentity_164 D P hP0, Valuation.map_neg]
    exact ofMulPow_3
  have hSubringIdentityEqBy_27 : w (subringIdentity D (x * P⁻¹)) ≤ M := by
    rw [subringIdentityIdentity_48 D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ subringIdentity_59 hSubringIdentityEqBy_22
  have hByIdentity_412 : w (jjImpl D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hOfMulPow_9
  have hByIdentity_393 : w (jjImpl D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hOfMulPow_12
  have hByIdentity_375 : w (jjImpl D δ P⁻¹ y) ≤ M := by
    have e : jjImpl D δ P⁻¹ y = (jjImpl D δ P⁻¹ y + jjImpl D δ P y) - jjImpl D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans hPrimrecSuccEqZero_6) hByIdentity_412
  have hByIdentity_741 : w (jjImpl D δ P⁻¹ x) ≤ M := by
    have e : jjImpl D δ P⁻¹ x = (jjImpl D δ P⁻¹ x + jjImpl D δ P x) - jjImpl D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans subringIdentity_59) hByIdentity_393
  have hByIdentity_460 : w (jjImpl D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hByIdentity_741
  have hByIdentity_865 : w (jjImpl D δ P⁻¹ P⁻¹) ≤ M := by
    rw [hself, map_zero]
    exact zero_le
  have hMulEqBy_207 : w (jjImpl D δ (x * P⁻¹) y) ≤ M := by
    have e : jjImpl D δ (x * P⁻¹) y = (jjImpl D δ (x * P⁻¹) y - jjImpl D δ x y - jjImpl D δ P⁻¹ y) +
        jjImpl D δ x y + jjImpl D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((haddImpl x P⁻¹ y hx hPi hy).trans hPrimrecSuccEqZero_6) hLeMaxLeftIdentity_26) hByIdentity_375
  have hMulEqBy_280 : w (jjImpl D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hMulEqBy_207
  have hMulEqBy_155 : w (jjImpl D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : jjImpl D δ (x * P⁻¹) P⁻¹ = (jjImpl D δ (x * P⁻¹) P⁻¹ - jjImpl D δ x P⁻¹ - jjImpl D δ P⁻¹ P⁻¹) +
        jjImpl D δ x P⁻¹ + jjImpl D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((haddImpl x P⁻¹ P⁻¹ hx hPi hPi).trans hSubringIdentityEqBy_22) hByIdentity_460) hByIdentity_865
  have hMulEqBy_242 : w (jjImpl D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact hMulEqBy_155
  have heightLeFinrank : ∀ g h : F, w (jjImpl D δ g h) ≤ M → w (subringIdentity D g) ≤ M → w (subringIdentity D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have b1Impl := ((hL' y (x * P⁻¹) P⁻¹ hy hMulNeMulNeZero_12 hPi).1).trans
    (hsq _ _ (heightLeFinrank _ _ hMulEqBy_280 hPrimrecSuccEqZero_6 hSubringIdentityEqBy_27) (heightLeFinrank _ _ hMulEqBy_242 hSubringIdentityEqBy_22 hSubringIdentityEqBy_27))
  have b2Impl := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (heightLeFinrank _ _ hLeMaxLeftIdentity_26 subringIdentity_59 hPrimrecSuccEqZero_6) (heightLeFinrank _ _ hByIdentity_375 hSubringIdentityEqBy_22 hPrimrecSuccEqZero_6))
  have b3Impl := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (heightLeFinrank _ _ hByIdentity_460 subringIdentity_59 hSubringIdentityEqBy_22) (heightLeFinrank _ _ hByIdentity_865 hSubringIdentityEqBy_22 hSubringIdentityEqBy_22))
  have b4Impl := (hFinitePlace_2 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (heightLeFinrank _ _ hByIdentity_412 ofMulPow_3 hPrimrecSuccEqZero_6) 2))
  have pointSubmoduleLePow := (hFinitePlace_2 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (heightLeFinrank _ _ hByIdentity_393 ofMulPow_3 subringIdentity_59) 2))
  have phiInProof := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' hSubringIdentityEqBy_22 2))
  have topIdentity_2 : subringIdentity D P⁻¹ ^ 2 = subringIdentity D P ^ 2 := by rw [subringIdentityIdentity_164 D P hP0, neg_sq]
  have key : natDegreeIdentity D δ q (y * P⁻¹) (x * P⁻¹) -
      (natDegreeIdentity D δ q x y - natDegreeIdentity D δ q x P - natDegreeIdentity D δ q y P + subringIdentity D P ^ 2) =
      (natDegreeIdentity D δ q (y * P⁻¹) (x * P⁻¹) - natDegreeIdentity D δ q y (x * P⁻¹) - natDegreeIdentity D δ q P⁻¹ (x * P⁻¹)) +
      (natDegreeIdentity D δ q (x * P⁻¹) y - natDegreeIdentity D δ q x y - natDegreeIdentity D δ q P⁻¹ y) +
      (natDegreeIdentity D δ q (x * P⁻¹) P⁻¹ - natDegreeIdentity D δ q x P⁻¹ - natDegreeIdentity D δ q P⁻¹ P⁻¹) +
      (natDegreeIdentity D δ q P⁻¹ y + natDegreeIdentity D δ q P y) + (natDegreeIdentity D δ q P⁻¹ x + natDegreeIdentity D δ q P x) +
      (natDegreeIdentity D δ q P⁻¹ P⁻¹ - subringIdentity D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + topIdentity_2
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ b1Impl b2Impl) b3Impl) b4Impl) pointSubmoduleLePow) phiInProof

theorem subringIdentityLeMax_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (ModelSequenceOfBlowupsCondition : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * natDegreeIdentity D δ q g (1 + h) - h ^ 2 * natDegreeIdentity D δ q g h -
        h * subringIdentity D g * (subringIdentity D h - subringIdentity D g)) ≤
        w 2 * max (w (jjImpl D δ g (1 + h))) (w (subringIdentity D g)) * w (subringIdentity D g))
    (hNeInProof_16 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2)
    (hHDistinct_2 : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (natDegreeIdentity D δ q g⁻¹ h + natDegreeIdentity D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (SubmoduleSubringCondition_4 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (jjImpl D δ g⁻¹ h + jjImpl D δ g h) ≤ w (subringIdentity D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * natDegreeIdentity D δ q g (x + y) - x ^ 2 * natDegreeIdentity D δ q g x -
      y ^ 2 * natDegreeIdentity D δ q g y - x * y * subringIdentity D g * (subringIdentity D x + subringIdentity D y + subringIdentity D g)) ≤
      w 2 * w x ^ 2 * max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
        (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
      (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (jjImpl D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have hLeMaxOfLeLeftIdentity_4 : w (jjImpl D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have hSubringIdentityEqLeMaxOfLeRight_5 : w (subringIdentity D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have hSubringIdentityEqLeMaxOfLeRight_4 : w (subringIdentity D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hSubringIdentityEqLeMaxOfLeRight_3 : w (subringIdentity D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, jjImpl D δ a b = -jjImpl D δ b a := fun a b => by
    unfold jjImpl symbol
    ring
  have sym : ∀ a b : F, natDegreeIdentity D δ q a b = natDegreeIdentity D δ q b a := fun a b => by
    unfold natDegreeIdentity
    rw [anti a b]
    ring
  have hOfMulPow_2 : ∀ a b : F, w (jjImpl D δ a b) = w (jjImpl D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, evalIdentity_119, -, hEvalIdentity_87⟩ := subringIdentityBound_15 D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have hytImpl : y = x * t := by
    rw [ht]
    field_simp
  have ht0Impl : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [hytImpl]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← hytImpl, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have hAddIdentity_417 : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have hSubmoduleGtSubmoduleCard : subringIdentity D t = subringIdentity D y - subringIdentity D x := by
    rw [ht, ← div_eq_mul_inv, subringIdentityEqSub_3 D hy hx]
    rfl
  have oinv : subringIdentity D x⁻¹ = -subringIdentity D x := by
    rw [← one_div, subringIdentityEqSub_3 D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold subringIdentity
    ring
  have hSubringIdentityEqBy_15 : w (subringIdentity D t) ≤ S := by
    rw [hSubmoduleGtSubmoduleCard]
    exact Valuation.map_sub_le _ hSubringIdentityEqLeMaxOfLeRight_3 hSubringIdentityEqLeMaxOfLeRight_4
  have hSubringIdentityEqBy_10 : w (subringIdentity D (1 + t)) ≤ S := by
    have e : subringIdentity D (1 + t) = t * subringIdentity D t / (1 + t) := by
      unfold subringIdentity
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, hAddIdentity_417, div_one, map_mul]
    exact (mul_le_mul' wt hSubringIdentityEqBy_15).trans (one_mul S).le
  have hByIdentity_672 : w (jjImpl D δ x⁻¹ g) ≤ S := by
    have e : jjImpl D δ x⁻¹ g = (jjImpl D δ x⁻¹ g + jjImpl D δ x g) - jjImpl D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((SubmoduleSubringCondition_4 x g hx hg).trans hSubringIdentityEqLeMaxOfLeRight_5) (by rw [hOfMulPow_2]; exact sjx)
  have hByIdentity_507 : w (jjImpl D δ t g) ≤ S := by
    have e : jjImpl D δ t g = (jjImpl D δ (y * x⁻¹) g - jjImpl D δ y g - jjImpl D δ x⁻¹ g) +
        jjImpl D δ y g + jjImpl D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) hByIdentity_672
    · exact (evalIdentity_119 y x⁻¹ g hy (inv_ne_zero hx) hg).trans hSubringIdentityEqLeMaxOfLeRight_5
    · rw [hOfMulPow_2]
      exact hLeMaxOfLeLeftIdentity_4
  have hAddEqBy_214 : w (jjImpl D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * jjImpl D δ (1 + t) g =
        ((1 + t) * jjImpl D δ (1 + t) g - t * jjImpl D δ t g) + t * jjImpl D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, hAddIdentity_417, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((hEvalIdentity_87 t g ht0Impl hg wt).trans hSubringIdentityEqLeMaxOfLeRight_5) ?_
    rw [map_mul]
    exact (mul_le_mul' wt hByIdentity_507).trans (one_mul S).le
  have hSizeEqMaxLe_4 : size D w δ x g ≤ S := max_le (by rw [hOfMulPow_2]; exact sjx) (max_le hSubringIdentityEqLeMaxOfLeRight_4 hSubringIdentityEqLeMaxOfLeRight_5)
  have hSizeEqMaxLe_2 : size D w δ (1 + t) g ≤ S := max_le hAddEqBy_214 (max_le hSubringIdentityEqBy_10 hSubringIdentityEqLeMaxOfLeRight_5)
  have hSizeEqMaxLe : size D w δ y g ≤ S := max_le (by rw [hOfMulPow_2]; exact hLeMaxOfLeLeftIdentity_4) (max_le hSubringIdentityEqLeMaxOfLeRight_3 hSubringIdentityEqLeMaxOfLeRight_5)
  have existsSubMembershipAdjoinIff : size D w δ x⁻¹ g ≤ S :=
    max_le hByIdentity_672 (max_le (by rw [oinv, Valuation.map_neg]; exact hSubringIdentityEqLeMaxOfLeRight_4) hSubringIdentityEqLeMaxOfLeRight_5)
  have hSizeEqMaxLe_3 : size D w δ g x ≤ S := max_le sjx (max_le hSubringIdentityEqLeMaxOfLeRight_5 hSubringIdentityEqLeMaxOfLeRight_4)
  have hE1 : w (natDegreeIdentity D δ q g (x + y) - natDegreeIdentity D δ q g x - natDegreeIdentity D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le hSizeEqMaxLe_4 hSizeEqMaxLe_2
  have hE2Impl : w ((1 + t) ^ 2 * natDegreeIdentity D δ q g (1 + t) - t ^ 2 * natDegreeIdentity D δ q g t -
      t * subringIdentity D g * (subringIdentity D y - subringIdentity D x - subringIdentity D g)) ≤ w 2 * S ^ 2 := by
    have h := ModelSequenceOfBlowupsCondition g t hg ht0Impl wt hAddIdentity_417
    rw [hSubmoduleGtSubmoduleCard] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [hOfMulPow_2]; exact hAddEqBy_214) hSubringIdentityEqLeMaxOfLeRight_5
  have hMap_3 : w (natDegreeIdentity D δ q g t - natDegreeIdentity D δ q g y + natDegreeIdentity D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : natDegreeIdentity D δ q g t - natDegreeIdentity D δ q g y + natDegreeIdentity D δ q g x =
        (natDegreeIdentity D δ q (y * x⁻¹) g - natDegreeIdentity D δ q y g - natDegreeIdentity D δ q x⁻¹ g) +
        (natDegreeIdentity D δ q x⁻¹ g + natDegreeIdentity D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((hHDistinct_2 x g hx hg).trans ?_)
    · gcongr
      exact max_le hSizeEqMaxLe existsSubMembershipAdjoinIff
    · gcongr
  have hMap_7 : w (natDegreeIdentity D δ q g x - subringIdentity D g * subringIdentity D x - subringIdentity D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (hNeInProof_16 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' hSubringIdentityEqLeMaxOfLeRight_5 hSubringIdentityEqLeMaxOfLeRight_4
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * natDegreeIdentity D δ q g (x + y) - x ^ 2 * natDegreeIdentity D δ q g x -
      y ^ 2 * natDegreeIdentity D δ q g y - x * y * subringIdentity D g * (subringIdentity D x + subringIdentity D y + subringIdentity D g) =
      (x + y) ^ 2 * (natDegreeIdentity D δ q g (x + y) - natDegreeIdentity D δ q g x - natDegreeIdentity D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * natDegreeIdentity D δ q g (1 + t) - t ^ 2 * natDegreeIdentity D δ q g t -
        t * subringIdentity D g * (subringIdentity D y - subringIdentity D x - subringIdentity D g)) +
      y ^ 2 * (natDegreeIdentity D δ q g t - natDegreeIdentity D δ q g y + natDegreeIdentity D δ q g x) +
      2 * x * y * (natDegreeIdentity D δ q g x - subringIdentity D g * subringIdentity D x - subringIdentity D g ^ 2) := by
    linear_combination (natDegreeIdentity D δ q g (1 + t) * (2 * x + x * t + y) -
      natDegreeIdentity D δ q g t * (y + x * t) - x * subringIdentity D g * (subringIdentity D y - subringIdentity D x - subringIdentity D g)) * hytImpl
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl hE1
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl hE2Impl
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) hMap_3
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) hMap_7


theorem addEqMax_6 : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * natDegreeIdentity D δ q g (x + y) - x ^ 2 * natDegreeIdentity D δ q g x - y ^ 2 * natDegreeIdentity D δ q g y -
      x * y * subringIdentity D g * (subringIdentity D x + subringIdentity D y + subringIdentity D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
        (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q hOneStrictBound_8 hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q hOneStrictBound_8 hap hfr
  obtain ⟨-, hNeInProof_16, -, hHDistinct_2⟩ := hNeSize hL K F D u hu w δ q hOneStrictBound_8 hap hfr
  obtain ⟨-, SubmoduleSubringCondition_4, -⟩ := yNeMax D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have ModelSequenceOfBlowupsCondition := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact subringIdentityLeMax_5 D w δ q hap h2 L1 ModelSequenceOfBlowupsCondition hNeInProof_16 hHDistinct_2 SubmoduleSubringCondition_4 g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := subringIdentityLeMax_5 D w δ q hap h2 L1 ModelSequenceOfBlowupsCondition hNeInProof_16 hHDistinct_2 SubmoduleSubringCondition_4 g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (jjImpl D δ g x)), max_comm (w (subringIdentity D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem subringIdentityLeMax_13 : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * natDegreeIdentity D δ q g (1 + (x + y)) - (x ^ 2 * natDegreeIdentity D δ q g x +
      y ^ 2 * natDegreeIdentity D δ q g y + x * y * subringIdentity D g * (subringIdentity D x + subringIdentity D y + subringIdentity D g)) -
      (x + y) * subringIdentity D g * (subringIdentity D (x + y) - subringIdentity D g)) ≤
      w 2 * max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨hb0Impl, -, hP1, -, -, -, -, hOfMulPow_12, hOfMulPow_9⟩ :=
    addNeSubringIdentity D w δ hap ofMulPow_2 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, hself, -⟩ := subringIdentityBound_15 D w δ hap ofMulPow_2
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hMdefImpl
  have hAevalEqRange : w (subringIdentity D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have toExtInProof_19 : w (subringIdentity D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have hJLeM : w (jjImpl D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have hGLeM : w (subringIdentity D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hAddIdentity_340 : w (jjImpl D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 hb0Impl hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (jjImpl D δ g (1 + (x + y)))) (w (subringIdentity D g)) * w (subringIdentity D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le hAddIdentity_340 hGLeM)) hGLeM)
  have hS : max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
      (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le hGLeM (max_le hAevalEqRange toExtInProof_19))
    · rcases hg with rfl | rfl
      · rw [hself, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact hJLeM
    · rcases hg with rfl | rfl
      · exact hJLeM
      · rw [hself, map_zero]; exact zero_le
  have hB := (addEqMax_6 hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy hb0Impl hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (jjImpl D δ g x)) (w (jjImpl D δ g y)))
        (max (w (subringIdentity D g)) (max (w (subringIdentity D x)) (w (subringIdentity D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * natDegreeIdentity D δ q g (1 + (x + y)) - (x ^ 2 * natDegreeIdentity D δ q g x +
      y ^ 2 * natDegreeIdentity D δ q g y + x * y * subringIdentity D g * (subringIdentity D x + subringIdentity D y + subringIdentity D g)) -
      (x + y) * subringIdentity D g * (subringIdentity D (x + y) - subringIdentity D g) =
      ((1 + (x + y)) ^ 2 * natDegreeIdentity D δ q g (1 + (x + y)) - (x + y) ^ 2 * natDegreeIdentity D δ q g (x + y) -
        (x + y) * subringIdentity D g * (subringIdentity D (x + y) - subringIdentity D g)) +
      ((x + y) ^ 2 * natDegreeIdentity D δ q g (x + y) - x ^ 2 * natDegreeIdentity D δ q g x - y ^ 2 * natDegreeIdentity D δ q g y -
        x * y * subringIdentity D g * (subringIdentity D x + subringIdentity D y + subringIdentity D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem subringIdentityIdentity_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    subringIdentity D (a / c) = subringIdentity D a - subringIdentity D c :=
  subringIdentityEqSub_3 D ha hc

theorem subringIdentityIdentity_190 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem subringIdentityIdentity_120 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : subringIdentity D (1 / g) = -subringIdentity D g := by
  rw [subringIdentityIdentity_127 D one_ne_zero hg]
  unfold subringIdentity
  simp

theorem subringIdentityIdentity_237 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * subringIdentity D g = D g := by
  unfold subringIdentity
  field_simp

theorem hcoordEachIdentity {F : Type} [Field F]
    (x y hSubringIdentity_2 matrixIndicatorIdentity hSubGt_3 hMap_291 N hcoordEach NumberFieldLamCondition hFxInProof hcoordEach_11 hcoordEach_14 hcoordEach_13 hcoordEach_12 : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (ofMulPow_3 : (1 + (x + y)) * hSubGt_3 = x * hSubringIdentity_2 + y * matrixIndicatorIdentity) (heightOneSpectrum_6 : (x + y) * hMap_291 = x * hSubringIdentity_2 + y * matrixIndicatorIdentity)
    (hyx : hcoordEach_12 = N) :
    x * hcoordEach / (-(1 + (x + y))) ^ 2 + matrixIndicatorIdentity * (hSubringIdentity_2 - matrixIndicatorIdentity + hSubGt_3) / -(1 + (x + y)) -
      (x * NumberFieldLamCondition + (matrixIndicatorIdentity - hSubGt_3) * (hSubringIdentity_2 - matrixIndicatorIdentity + -hSubGt_3)) =
    -(2 * (matrixIndicatorIdentity * (hSubringIdentity_2 - matrixIndicatorIdentity) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - hSubringIdentity_2 ^ 2 * (x * y + 1) + hSubringIdentity_2 * matrixIndicatorIdentity * (y + 2)
        - matrixIndicatorIdentity ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (hcoordEach - (N + hSubringIdentity_2 ^ 2 + matrixIndicatorIdentity ^ 2))
      - x * (NumberFieldLamCondition - (N - hcoordEach_14 - hcoordEach_13 + hSubGt_3 ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * hcoordEach_14 - (x ^ 2 * hFxInProof + y ^ 2 * N
        + x * y * hSubringIdentity_2 * (hSubringIdentity_2 + matrixIndicatorIdentity + hSubringIdentity_2)) - (x + y) * hSubringIdentity_2 * (hMap_291 - hSubringIdentity_2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * hcoordEach_13 - (x ^ 2 * hcoordEach_12 + y ^ 2 * hcoordEach_11
        + x * y * matrixIndicatorIdentity * (hSubringIdentity_2 + matrixIndicatorIdentity + matrixIndicatorIdentity)) - (x + y) * matrixIndicatorIdentity * (hMap_291 - matrixIndicatorIdentity))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (hFxInProof - hSubringIdentity_2 ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (hcoordEach_11 - matrixIndicatorIdentity ^ 2) := by
  have e1 : hSubGt_3 = (x * hSubringIdentity_2 + y * matrixIndicatorIdentity) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination ofMulPow_3
  have e2 : hMap_291 = (x * hSubringIdentity_2 + y * matrixIndicatorIdentity) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination heightOneSpectrum_6
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem mulLeT_4 {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem addEqSubringIdentity_12 : ModelCondition → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * natDegreeIdentity D δ q (-y) (-x) / r ^ 2 + subringIdentity D y * (subringIdentity D (x / y) + subringIdentity D r) / r) -
      (x * natDegreeIdentity D δ q (-y / r) (-x / r) + subringIdentity D (y / r) * (subringIdentity D (x / y) + subringIdentity D (1 / r)))) ≤
      w 2 * max (w (subringIdentity D y) * w (subringIdentity D x - subringIdentity D y)) (w x * max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := hNeSize hL K F D u hu w δ q h2 hap hfr
  have hD := yNeSubringIdentity hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := addEqMax_9 hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have hEvalNeZero := subringIdentityLeMax_13 hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have polynomialEval_19 := subringIdentityLeMax_13 hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have ecInProof_2 := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have ecInProof_3 := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (natDegreeIdentity D δ q x y) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have hSumMemRange : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, subringIdentityIdentity_127 D hy hSumMemRange,
    subringIdentityIdentity_120 D hSumMemRange, subringIdentityIdentity_190, subringIdentityIdentity_127 D hx hy]
  have ofMulPow_3 : (1 + (x + y)) * subringIdentity D (1 + (x + y)) = x * subringIdentity D x + y * subringIdentity D y := by
    rw [subringIdentityIdentity_237 D hP0, subringIdentityIdentity_237 D hx, subringIdentityIdentity_237 D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have heightOneSpectrum_6 : (x + y) * subringIdentity D (x + y) = x * subringIdentity D x + y * subringIdentity D y := by
    rw [subringIdentityIdentity_237 D hs0, subringIdentityIdentity_237 D hx, subringIdentityIdentity_237 D hy,
      map_add]
  rw [hcoordEachIdentity x y (subringIdentity D x) (subringIdentity D y) (subringIdentity D (1 + (x + y))) (subringIdentity D (x + y))
    (natDegreeIdentity D δ q x y) (natDegreeIdentity D δ q (-y) (-x))
    (natDegreeIdentity D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (natDegreeIdentity D δ q x x) (natDegreeIdentity D δ q y y)
    (natDegreeIdentity D δ q x (1 + (x + y))) (natDegreeIdentity D δ q y (1 + (x + y))) (natDegreeIdentity D δ q y x)
    hP0 hs0 ofMulPow_3 heightOneSpectrum_6 (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have hw2Impl : w 2 ≤ 1 := h2.le
  have subringIdentity_59 : w (subringIdentity D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hPrimrecSuccEqZero_6 : w (subringIdentity D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have logHeightInProof_11 : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (subringIdentity D y) * w (subringIdentity D x - subringIdentity D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have submoduleSubfield_55 : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have hSqrtEqSqrtNonneg : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (natDegreeIdentity D δ q x y * (x * y + x + y) - subringIdentity D x ^ 2 * (x * y + 1) +
      subringIdentity D x * subringIdentity D y * (y + 2) - subringIdentity D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have i1Impl : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le i1Impl hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hSqrtEqSqrtNonneg _ subringIdentity_59) (w.map_add_le i1Impl w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ subringIdentity_59 hPrimrecSuccEqZero_6) (w.map_add_le hwy hw2Impl)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hSqrtEqSqrtNonneg _ hPrimrecSuccEqZero_6) (w.map_add_le (w.map_add_le i1Impl hwy) hw2Impl)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' submoduleSubfield_55).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one]
    exact mulLeT_4 le_rfl hD hT
  · rw [Valuation.map_mul]
    exact mulLeT_4 le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one]
    exact mulLeT_4 le_rfl hEvalNeZero hT
  · rw [Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one]
    exact mulLeT_4 le_rfl polynomialEval_19 hT
  · rw [Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one, Valuation.map_pow, pow_succ]
    exact mulLeT_4 (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (ecInProof_2.trans (mul_le_mul' le_rfl (pow_le_pow_left' subringIdentity_59 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, logHeightInProof_11, div_one, Valuation.map_mul]
    exact mulLeT_4 (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (ecInProof_3.trans (mul_le_mul' le_rfl (pow_le_pow_left' hPrimrecSuccEqZero_6 2))) hT

theorem maxIdentity_247 : Val fun D u w _ _ => pairedWronskianRatio D w u < maxWronskianRatio D w u → ¬ CondSuccCondition D w u →
    w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h3Impl
  have hCoeffNeOneNeZero : u 3 ≠ 0 := hu.ne 3
  have hPowIdentity_11 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hCoeffNeOneNeZero
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 hPowIdentity_11)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have realInProof_36 : w (u 0 + u 1) < w (u 3) := by
      rw [h3Impl]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have hgeImpl : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, realInProof_36⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) hgeImpl
  refine ⟨div_ne_zero (hu.ne 0) hCoeffNeOneNeZero, div_ne_zero (hu.ne 1) hCoeffNeOneNeZero, hlt _ (by rw [h3Impl]; exact h0),
    hlt _ (by rw [h3Impl]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem powBoundIdentity_13 {F : Type} [Field F] (a0 a2 a3 f1 f2 oneMemPow powBoundInProof oneBound mulBoundInProof_4 powBoundInProof_18 : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + oneMemPow * (powBoundInProof + oneBound) / a2) - (a0 * f2 / a3 ^ 2 + mulBoundInProof_4 * (powBoundInProof + powBoundInProof_18) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + oneMemPow * (powBoundInProof + oneBound) / (a2 / a3)) -
        (a0 / a3 * f2 + mulBoundInProof_4 * (powBoundInProof + powBoundInProof_18))) / a3 := by
  field_simp

theorem powIdentity_1186 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    isUnitIffEval w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold isUnitIffEval
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem subringIdentityLeEquiv : Val fun D u w δ q => w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u → ∀ W : Γ,
    w ((u 0 / u 3 * natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        subringIdentity D (u 1 / u 3) * (subringIdentity D (u 0 / u 3 / (u 1 / u 3)) + subringIdentity D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * natDegreeIdentity D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        subringIdentity D (u 1 / u 3 / (u 2 / u 3)) * (subringIdentity D (u 0 / u 3 / (u 1 / u 3)) + subringIdentity D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    isUnitIffEval w u ((u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + subringIdentity D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        gam D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hPowLePowLeft_2 ofMulPow_4 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : prodMemF D δ q (u ∘ Equiv.swap 0 2) = natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show natDegreeIdentity D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : gam D u = subringIdentity D (u 0 / u 3 / (u 1 / u 3)) + subringIdentity D (u 2 / u 3) := by
    show subringIdentity D (u 0 / u 1) + subringIdentity D (u 2 / u 3) = _
    congr 2
    field_simp
  have e3Impl : prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show natDegreeIdentity D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have e4 : subringIdentity D (u 1 / u 2) = subringIdentity D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have e5 : gam D (u ∘ Equiv.swap 2 3) =
      subringIdentity D (u 0 / u 3 / (u 1 / u 3)) + subringIdentity D (1 / (u 2 / u 3)) := by
    show subringIdentity D (u 0 / u 1) + subringIdentity D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, e3Impl, e4, e5, powBoundIdentity_13 _ _ _ _ _ _ _ _ _ _ h2 h3,
    powIdentity_1186 w u hu.ne (hPowLePowLeft_2.trans ofMulPow_4.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem maxBound_177 (X Y Ox maxBoundMaxNonnegative_2 maxBoundMaxNonnegative_3 J maxBoundMaxNonnegative maxWronskianRatio nn s maxNonnegative : Γ) (hX : X ≤ 1) (hYLeS : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * maxBoundMaxNonnegative_2 ^ 7 ≤ maxWronskianRatio) (hAddNeZero_2 : X * Ox ^ 7 ≤ maxWronskianRatio)
    (h01Impl : X * Y * maxBoundMaxNonnegative_3 ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ maxNonnegative) (hJImpl : maxBoundMaxNonnegative ≤ max J (max Ox maxBoundMaxNonnegative_2)) :
    X * Y ^ 2 * max (maxBoundMaxNonnegative_2 * maxBoundMaxNonnegative_3) (X * max maxBoundMaxNonnegative (max Ox maxBoundMaxNonnegative_2) ^ 2) ^ 7 ≤
      max (maxWronskianRatio * nn) (max ((s * maxWronskianRatio) ^ 2) (maxNonnegative ^ 2)) := by
  have hM : max maxBoundMaxNonnegative (max Ox maxBoundMaxNonnegative_2) ≤ max J (max Ox maxBoundMaxNonnegative_2) := max_le hJImpl (le_max_right _ _)
  rcases le_total (maxBoundMaxNonnegative_2 * maxBoundMaxNonnegative_3) (X * max maxBoundMaxNonnegative (max Ox maxBoundMaxNonnegative_2) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max Ox maxBoundMaxNonnegative_2) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ maxNonnegative ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have hs2Impl : maxWronskianRatio ^ 2 * (1 * s ^ 2) ≤ max (maxWronskianRatio * nn) (max ((s * maxWronskianRatio) ^ 2) (maxNonnegative ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice Ox maxBoundMaxNonnegative_2 with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * Ox ^ 2) ^ 7 = (X * Ox ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ maxWronskianRatio ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' hAddNeZero_2 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hYLeS 2))
          _ ≤ _ := hs2Impl
      · calc X * Y ^ 2 * (X * maxBoundMaxNonnegative_2 ^ 2) ^ 7 = (Y * maxBoundMaxNonnegative_2 ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ maxWronskianRatio ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := hs2Impl
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (maxBoundMaxNonnegative_2 * maxBoundMaxNonnegative_3) ^ 7 = (Y * maxBoundMaxNonnegative_2 ^ 7) * (X * Y * maxBoundMaxNonnegative_3 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxWronskianRatio * nn := mul_le_mul' h13 h01Impl
      _ ≤ _ := le_max_left _ _

theorem maxIdentity_82 : Val fun D u w δ _ => pairedWronskianRatio D w u < maxWronskianRatio D w u → ¬ CondSuccCondition D w u →
    w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (subringIdentity D (u 1 / u 3)) * w (subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (jjImpl D δ (u 0 / u 3) (u 1 / u 3))) (max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      maxNonnegative_2 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h3Impl
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    maxIdentity_247 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h3Impl
  have hNeInProof := hu.ne
  have hu0 := hNeInProof 0
  have hu1 := hNeInProof 1
  have hu3 := hNeInProof 3
  have hA : maxCoordinateValuation w u ≠ 0 := by rw [← h3Impl]; exact (Valuation.ne_zero_iff w).2 (hNeInProof 3)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have natDegreeBound : ∀ (a : F) (n : ℕ), w a / maxCoordinateValuation w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, h3Impl]
  have hNonnegativeEqKey : pp D w u 1 3 = w (u 1 / u 3) * w (subringIdentity D (u 1 / u 3)) ^ 7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [natDegreeBound, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have addIdentity_62 : pp D w u 0 3 = w (u 0 / u 3) * w (subringIdentity D (u 0 / u 3)) ^ 7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [natDegreeBound, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have zMod_11 : subringIdentity D (u 0 / u 1) = subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3) := by
    rw [subringIdentityEqSub_3 D (hNeInProof 0) (hNeInProof 1), subringIdentityEqSub_3 D (hNeInProof 0) (hNeInProof 3),
      subringIdentityEqSub_3 D (hNeInProof 1) (hNeInProof 3)]
    ring
  have invPosCastPosLt : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3)) ^ 7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [zMod_11, natDegreeBound, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hNonnegativeEqUnfold : pp D w u 0 1 ≤ pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / maxCoordinateValuation w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, h3Impl]
  have hscImpl : smallerPairValuationRatio w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [h2', h3Impl, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, h3Impl]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (hNeInProof 3)
  have hJImpl : w (jjImpl D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (jjImpl D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (subringIdentity D (u 0 / u 3))) (w (subringIdentity D (u 1 / u 3)))) := by
    obtain ⟨-, -, locInProof_63⟩ := yNeMax D w δ hap ofMulPow_2
    have h3 := locInProof_63 _ _ hx hy
    have e : jjImpl D δ (u 0 / u 3) (u 1 / u 3) = (jjImpl D δ (u 0 / u 3) (u 1 / u 3) -
        jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : maxNonnegative D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold Arithmetic.LevelSeven.matrixIdentityEqToP
    have hac : Arithmetic.FourTermSeventhPowers.existsFrameFlat u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : maxCoordinateValuation w (Arithmetic.FourTermSeventhPowers.existsFrameFlat u) = maxCoordinateValuation w u := by rw [hac, leAntisymmUnfoldEq_2]
    have hprodImpl : (∏ i, Arithmetic.FourTermSeventhPowers.existsFrameFlat u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : Arithmetic.FourTermSeventhPowers.existsFrameFlat u 1 = u 3 := rfl
    have a2 : Arithmetic.FourTermSeventhPowers.existsFrameFlat u 2 = u 0 := rfl
    have a3 : Arithmetic.FourTermSeventhPowers.existsFrameFlat u 3 = u 1 := rfl
    have hPowEqZpowNeg : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have hPermIdentity : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have hMapDivIdentity_3 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', h3Impl, div_self hA]
    rw [hnA, hprodImpl, a1, a2, a3, hPowEqZpowNeg, hPermIdentity, natDegreeBound, key, map_mul, map_mul, map_mul, map_pow, hMapDivIdentity_3,
      mul_one]
  have polynomialPadicAlgCl_2 := maxBound_177 (w (u 0 / u 3)) (w (u 1 / u 3)) (w (subringIdentity D (u 0 / u 3)))
    (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 0 / u 3) - subringIdentity D (u 1 / u 3)))
    (w (jjImpl D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (jjImpl D δ (u 0 / u 3) (u 1 / u 3))) (maxWronskianRatio D w u) (pairedWronskianRatio D w u) (w (u 0 / u 3 + u 1 / u 3))
    (maxNonnegative D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← hNonnegativeEqKey]; exact hep 1 3) (by rw [← addIdentity_62]; exact hep 0 3)
    (by rw [← invPosCastPosLt]; exact hNonnegativeEqUnfold) hjs.symm.le hJImpl
  refine (pow_le_pow_left' polynomialPadicAlgCl_2 7).trans ?_
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hs, hscImpl]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * maxWronskianRatio D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * maxWronskianRatio D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (maxWronskianRatio D w u * pairedWronskianRatio D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * maxWronskianRatio D w u) ^ 2) (maxNonnegative D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * maxWronskianRatio D w u) ^ 2) (maxNonnegative D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end subLePow_9

theorem equivIdentity_55 : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => pairedWronskianRatio D w u < maxWronskianRatio D w u →
    ¬ CondSuccCondition D w u → w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w (u 2) = maxCoordinateValuation w u →
    w (u 3) = maxCoordinateValuation w u →
    isUnitIffEval w u ((u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * prodMemF D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + subringIdentity D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        gam D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * maxNonnegative_2 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h3Impl
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    subLePow_9.maxIdentity_247 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h3Impl
  have hH := subLePow_9.addEqSubringIdentity_12 hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (subLePow_9.subringIdentityLeEquiv K F D u hu w δ q h2 hap hfr h2' h3Impl _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (subLePow_9.maxIdentity_82 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h3Impl)

theorem subLePow_9 : AlgImpl → EquivPermCondition_2 → Val fun D u w δ q => ∀ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u →
    (∀ j, ¬ CondSuccCondition D w (toFunInvFun j u)) → w (u 0) < maxCoordinateValuation w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → GamEquivCondition D w δ q u E → GamEquivCondition D w δ q (u ∘ σ) E' →
      isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * maxNonnegative_2 D w δ (toFunInvFun i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE hEImpl
  have hle := unfoldLeSupLe w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0Impl, -⟩ | ⟨-, h2', h3Impl, rfl⟩⟩
  · exact absurd (by rw [uIdentity_48]; exact hN) (hnn 0)
  · exact absurd h0Impl (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = maxCoordinateValuation w u → w (u 0 + u k) = maxCoordinateValuation w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, toFunInvFun j u 0 = u 0 := fun j => by
    simp only [toFunInvFun, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, toFunInvFun j u 1 = u j.succ := fun j => by simp [toFunInvFun]
  have notSubringGen : w (toFunInvFun i u 0 + toFunInvFun i u 1) ≠ maxCoordinateValuation w u := fun hj => by
    have hvImpl : SubMatrixRelEqCases D (toFunInvFun i u) := equivSumComp D u hu _
    have hn : maxCoordinateValuation w (toFunInvFun i u) = maxCoordinateValuation w u := leAntisymmUnfoldEq_2 w u _
    have h' := nonnegativeBound_18 D w (toFunInvFun i u) hvImpl (hj.trans hn.symm)
    have he : maxWronskianRatio D w (toFunInvFun i u) = maxWronskianRatio D w u := leAntisymmUnfoldEq_3 D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have hi0Impl : i = 0 := by
    by_contra hNeInProof
    apply notSubringGen
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl hNeInProof
    · simpa using h2'
    · simpa using h3Impl
  subst hi0Impl
  rw [uIdentity_48] at hi ⊢
  have h1 : w (u 1) < maxCoordinateValuation w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => notSubringGen ?_
    rw [t0, t1]
    exact hsum _ h1
  have hNu : ¬ CondSuccCondition D w u := by simpa [uIdentity_48] using hnn 0
  rcases equivIdentity_46 σ hσ with rfl | rfl | ⟨hs1, hAddEqValuation_3⟩
  · rcases hEImpl with ⟨hN', -⟩ | ⟨-, ⟨h0Impl, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') hNu
    · exact absurd (by simpa [leAntisymmUnfoldEq_2] using h0Impl) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, integralIdentityEq]
      exact zero_le
  · rcases hEImpl with ⟨hN', -⟩ | ⟨-, ⟨h0Impl, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply hNu
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq h3Impl.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, leAntisymmUnfoldEq_2] at h0Impl
      exact ne_of_lt h0 h0Impl
    · exact equivIdentity_55 hA hS K F D u hu w δ q h2 hap hfr hi hNu h0 h1 h2' h3Impl
  · have hσ1 : w (u (σ 1)) = maxCoordinateValuation w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', h3Impl]
    exfalso
    rcases hEImpl with ⟨hN', -⟩ | ⟨-, ⟨h0Impl, -⟩ | ⟨-, hPowEqH2, hPowEqPowBound_14, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, leAntisymmUnfoldEq_2] at h0Impl
      exact ne_of_lt h0 h0Impl
    · rw [leAntisymmUnfoldEq_2] at hPowEqH2 hPowEqPowBound_14
      simp only [Function.comp_apply] at hPowEqH2 hPowEqPowBound_14
      rcases hAddEqValuation_3 with h | h
      · rw [h] at hPowEqH2
        exact ne_of_lt h1 hPowEqH2
      · rw [h] at hPowEqPowBound_14
        exact ne_of_lt h1 hPowEqPowBound_14

end equivSwap

theorem equivSwap : AlgPlaceMaxCondition_2 := by
  refine equivSwap.ofMulPow ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have hUnivEqBy_6 : matrixIdentityEqToP D w δ u ≤ Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have integerInProof_16 : CondSuccCondition D w u → dEqAdd D w δ u = maxNonnegative_2 D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : NonnegativeMaxNonnegativeCondition D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', h3Impl, rfl⟩⟩
      · rw [integerInProof_16 hN, equivSwap.gamEqSubringIdentity K F D u hu δ q]
        exact equivSwap.valGtSubringIdentity hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [equivSwap.equivSwapEq_3 hS D u hu w δ q h2 hap hfr i hi]
        exact equivSwap.algVal hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [equivSwap.equivSwapEq_3 hS D u hu w δ q h2 hap hfr i hi]
        exact equivSwap.equivIdentity_29 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' h3Impl
    · rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', h3Impl, rfl⟩⟩
      · exact absurd (equivSwap.uIdentity_46 D w u hN) hz
      · exact (equivSwap.valEqMax K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl hUnivEqBy_6) 14)
      · exact (equivSwap.equivIdentity_43 K F D u hu w δ q h2 hap hfr h2' h3Impl).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ hEImpl
    by_cases hz : NonnegativeMaxNonnegativeCondition D w u
    · by_cases hN : CondSuccCondition D w u
      · have hEqImpl : E = gam_3 D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [equivSwap.uIdentity_48]; exact hN) (hnn 0)
        subst hEqImpl
        obtain ⟨hG1Impl, hG2Impl⟩ := equivSwap.equivIdentity_35 K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases hEImpl with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases hG1Impl hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, equivSwap.integralIdentityEq]
            exact zero_le
          · rw [integerInProof_16 hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact equivSwap.valGtGam hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := hG2Impl
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, hE0⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [equivSwap.equivSwapEq_3 hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (equivSwap.unfoldLeSupLe w u 0) with h0 | h0
          · exact equivSwap.subLePow_8 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, hE0⟩) hEImpl
          · exact equivSwap.subLePow_9 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, hE0⟩) hEImpl
    · rw [Arithmetic.LevelSeven.dEqAdd, dif_neg hz]
      rcases eq_or_lt_of_le (equivSwap.unfoldLeSupLe w u 0) with h0 | h0
      · exact equivSwap.subLeMax_21 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hEImpl
      · exact equivSwap.subLeMax_33 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE hEImpl

end Arithmetic.LevelSeven
