import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace submoduleInProof_397

theorem ofLexIdentity_13 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [logLeNatAbs, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem primrecSuccEqOfLex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [primrecSucc, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem mulBoundInProof_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, ofLexIdentity_13, ofLexIdentity_13, ofLexIdentity_13, toAdd_mul]
  rfl

theorem logInvEq {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, ofLexIdentity_13, ofLexIdentity_13, toAdd_inv]
  rfl

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [ofLexIdentity_13, ofLexIdentity_13] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem negLeNegIffLogLeLogLe {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (xLtY hx (not_le.mp c)))

theorem maxIdentity_21 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (negLeNegIffLogLeLogLe hx h)]
  · rw [max_eq_left h, max_eq_left (negLeNegIffLogLeLogLe hy h)]

theorem maxIff {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def AtTopCondition (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ logLeNatAbs x = logLeNatAbs y

theorem AtTopCondition.reflImpl (x : Γ) : AtTopCondition x x := ⟨Iff.rfl, rfl⟩

theorem AtTopCondition.symm {x y : Γ} (h : AtTopCondition x y) : AtTopCondition y x := ⟨h.1.symm, h.2.symm⟩

theorem AtTopCondition.trans {x y z : Γ} (h : AtTopCondition x y) (h' : AtTopCondition y z) : AtTopCondition x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem AtTopCondition.mul {x y x' y' : Γ} (h : AtTopCondition x x') (h' : AtTopCondition y y') : AtTopCondition (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [mulBoundInProof_5 hx hy, mulBoundInProof_5 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem AtTopCondition.fderivIdentity {x x' : Γ} (h : AtTopCondition x x') : AtTopCondition x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [logInvEq hx, logInvEq (mt h.1.mpr hx), h.2]

theorem AtTopCondition.evalLePow {x y x' y' : Γ} (h : AtTopCondition x x') (h' : AtTopCondition y y') : AtTopCondition (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.fderivIdentity

theorem AtTopCondition.pow {x x' : Γ} (h : AtTopCondition x x') (n : ℕ) : AtTopCondition (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact AtTopCondition.reflImpl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem AtTopCondition.max {x y x' y' : Γ} (h : AtTopCondition x x') (h' : AtTopCondition y y') : AtTopCondition (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [maxIff, maxIff, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [maxIdentity_21 hx hy, maxIdentity_21 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem AtTopCondition.submoduleEqTop {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, AtTopCondition (f i) (g i)) :
    AtTopCondition (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact AtTopCondition.reflImpl _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem maxIdentity_194 {x y c : Γ} (h : AtTopCondition x y) : logLeNatAbs (max x c) = logLeNatAbs (max y c) := by
  have := (h.max (AtTopCondition.reflImpl c)).2
  exact this

theorem mapEqZeroSize {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : AtTopCondition (S.w d g) (S.finsuppStrictBound g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem aEqB_16 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : logLeNatAbs x = logLeNatAbs y) (h2 : primrecSucc x = primrecSucc y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_13, ofLexIdentity_13] at h1
  rw [primrecSuccEqOfLex, primrecSuccEqOfLex, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem twoNeZeroSizeEq {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine aEqB_16 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.hPrimrecSuccEqZero]
  have := S.const d 2
  rwa [map_ofNat] at this

end submoduleInProof_397

namespace submoduleInProof_397

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, primrecSuccEqOfLex, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem primrecSuccIdentity_4 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_inv]
  rfl

theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (h0x : primrecSucc x = 0) (hPrimrecSuccEqZero_9 : primrecSucc y = 0) (h : x < y) :
    logLeNatAbs x < logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (negLeNegIffLogLeLogLe hx h.le) with h' | h'
  · exact h'
  · exact absurd (aEqB_16 hx hy h' (h0x.trans hPrimrecSuccEqZero_9.symm)) h.ne

theorem detFinThreeLt {x y x' y' : Γ} (hx : AtTopCondition x x') (hy : AtTopCondition y y') (hy0 : y ≠ 0)
    (h : logLeNatAbs x < logLeNatAbs y) : x' < y' :=
  xLtY (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, AtTopCondition (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem detFinThree : AtTopCondition (maxCoordinateValuation w a) (maxCoordinateValuation w' a) := AtTopCondition.submoduleEqTop _ fun i _ => hw (a i)

theorem detFinThree_5 : AtTopCondition (maxWronskianRatio D w a) (maxWronskianRatio D w' a) :=
  (AtTopCondition.submoduleEqTop _ fun _ _ => hw _).evalLePow ((detFinThree hw a).pow 2)

theorem nonnegativeInProof_7 : AtTopCondition (pairedWronskianRatio D w a) (pairedWronskianRatio D w' a) :=
  ((hw _).max (hw _)).evalLePow ((detFinThree hw a).pow 2)

theorem unfoldMax : AtTopCondition (smallerPairValuationRatio w a) (smallerPairValuationRatio w' a) := by
  unfold smallerPairValuationRatio
  refine AtTopCondition.evalLePow ?_ (detFinThree hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have e1' := h1.1.mp e1
      rw [e1, e1', min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have e2' := h2.1.mp e2
      rw [e2, e2', min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have n2Impl := mt h2.1.mpr e2
    rcases lt_trichotomy (logLeNatAbs (max (w (a 0)) (w (a 1)))) (logLeNatAbs (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (xLtY e2 l).le,
        min_eq_left (detFinThreeLt h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (xLtY e1 l).le,
        min_eq_right (detFinThreeLt h2 h1 e1 l).le, h2.2]

theorem maxInProof_111 : AtTopCondition (firstPairValuationRatio w a) (firstPairValuationRatio w' a) := ((hw _).max (hw _)).evalLePow (detFinThree hw a)

theorem detFinThree_4 : AtTopCondition (eighthPowerGapRatio w a) (eighthPowerGapRatio w' a) := (hw _).evalLePow ((detFinThree hw a).pow 8)

theorem detFinThree_3 : AtTopCondition (firstWronskianRatio D w a) (firstWronskianRatio D w' a) := (hw _).evalLePow ((detFinThree hw a).pow 2)

theorem detFinThree_11 (k : Fin 4) : AtTopCondition (scaledMinorValuationRatio D w δ a k) (scaledMinorValuationRatio D w' δ a k) :=
  (hw _).evalLePow ((detFinThree hw a).pow 3)

theorem detFinThree_2 : AtTopCondition (maxScaledMinorRatio D w δ a) (maxScaledMinorRatio D w' δ a) := AtTopCondition.submoduleEqTop _ fun k _ => detFinThree_11 D hw δ a k

theorem maxInProof_109 : AtTopCondition (weightedWronskianRatio D w a) (weightedWronskianRatio D w' a) :=
  (((detFinThree_5 D hw a).pow 4).mul ((detFinThree_4 hw a).pow 2)).evalLePow
    (((maxInProof_111 hw a).pow 4).mul ((detFinThree_4 hw a).max ((hw 4).mul ((maxInProof_111 hw a).pow 8))))

end
end submoduleInProof_397

namespace submoduleInProof_397

def DisjointSubgroupEquivCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  maxNonnegative_3 D w δ b ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2

theorem nonnegativeIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    maxNonnegativeNonnegative D w δ b = if DisjointSubgroupEquivCondition D w δ b then pairedWronskianRatio D w b * maxWronskianRatio D w b else univSup_4 D w δ b := by
  unfold maxNonnegativeNonnegative; exact if_congr Iff.rfl rfl rfl

theorem aIdentity_140 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : subMemSubmodule a ζ (0, false) = a := by
  simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]

theorem finCasesEq_18 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    existsFrameFlat b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem iIdentity_23 (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem unfoldLeAntisymmEq_53 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [finCasesEq_18]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (existsFrameFlat b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [finCasesEq_18, iIdentity_23] at this
    exact this

theorem detFinThreeEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (existsFrameFlat b) i j =
      coordinateWronskian D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [coordinateWronskian, finCasesEq_18]

theorem unfoldLeAntisymmEq_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_53]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [detFinThreeEq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [detFinThreeEq, iIdentity_23] at this
    exact this

theorem nonnegativeIdentity_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [unfoldLeAntisymmEq_53, show coordinateWronskian D (existsFrameFlat b) 0 1 = coordinateWronskian D b 2 3 from rfl,
    show coordinateWronskian D (existsFrameFlat b) 2 3 = coordinateWronskian D b 0 1 from rfl, max_comm]

theorem nonnegativeIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    pairedWronskianRatio D w (resultantIffRoots s b) * maxWronskianRatio D w (resultantIffRoots s b) = pairedWronskianRatio D w b * maxWronskianRatio D w b := by
  cases s
  · rfl
  · show pairedWronskianRatio D w (existsFrameFlat b) * maxWronskianRatio D w (existsFrameFlat b) = _
    rw [nonnegativeIdentity_16, unfoldLeAntisymmEq_15]

theorem nonnegativeInProof_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    AtTopCondition (pairedWronskianRatio D (S.w d) (subMemSubmodule a ζ (i, s)) * maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i, s)))
      (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, s0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, s0))) := by
  unfold subMemSubmodule
  rw [nonnegativeIdentity_12, nonnegativeIdentity_12]
  exact (nonnegativeInProof_7 D (mapEqZeroSize S d) _).mul (detFinThree_5 D (mapEqZeroSize S d) _)

theorem addIdentity_781 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    equivPermLam k (existsFrameFlat b) = equivPermLam (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem addIdentity_756 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    equivPermLam k b = equivPermLam (k + 2) (existsFrameFlat b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem univSupIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    univSup_4 D w δ (subMemSubmodule a ζ (i, s)) = univSup_4 D w δ (subMemSubmodule a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => derivativeInProof_2 D w δ (equivPermLam k (resultantIffRoots true (evalEqZero_3 ζ i a)))) =
      Finset.univ.sup (fun k => derivativeInProof_2 D w δ (equivPermLam k (resultantIffRoots false (evalEqZero_3 ζ i a))))
    simp only [resultantIffRoots, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [addIdentity_781]
      exact Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k (evalEqZero_3 ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [addIdentity_756]
      exact Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k (existsFrameFlat (evalEqZero_3 ζ i a))))
        (Finset.mem_univ _)

theorem oneIdentity_464 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd h8Impl (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h8Impl (one_lt_pow₀ h (by norm_num)).ne'

theorem leSupMemUnivLe_5 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (subMemSubmodule a ζ q i) ≤ maxCoordinateValuation w a := by
  have hle : ∀ j, w (a j) ≤ maxCoordinateValuation w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ, hle]

theorem supLeLtOfLtOfLeLt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (hNeInProof : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) :
    w (subMemSubmodule a ζ q 0) < maxCoordinateValuation w a ∧ w (subMemSubmodule a ζ q 1) < maxCoordinateValuation w a := by
  have hb : maxCoordinateValuation w (subMemSubmodule a ζ q) ≤ maxCoordinateValuation w a := Finset.sup_le fun i _ => leSupMemUnivLe_5 w a ζ hζ q i
  have hM : 0 < maxCoordinateValuation w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNeInProof 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (subMemSubmodule a ζ q 0) ≤ maxCoordinateValuation w (subMemSubmodule a ζ q) :=
    Finset.le_sup (f := fun i => w (subMemSubmodule a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (subMemSubmodule a ζ q 1) ≤ maxCoordinateValuation w (subMemSubmodule a ζ q) :=
    Finset.le_sup (f := fun i => w (subMemSubmodule a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : maxCoordinateValuation w (subMemSubmodule a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < maxCoordinateValuation w (subMemSubmodule a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem powStrictBound_130 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem mvPolynomialExistsMemEqSup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < maxCoordinateValuation w a) : False := by
  obtain ⟨mvPolynomialInProof, -, hk0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have hMatrixIdentity_3 : w (a mvPolynomialInProof) = maxCoordinateValuation w a := hk0Impl.symm
  have hk : mvPolynomialInProof = k := by
    by_contra c; exact absurd hMatrixIdentity_3 (h mvPolynomialInProof c).ne
  subst hk
  have e := hs.eq
  have key : w (a mvPolynomialInProof ^ 8) < maxCoordinateValuation w a ^ 8 := by
    fin_cases mvPolynomialInProof <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 1 (by decide)))
        (powStrictBound_130 w (h 2 (by decide)))) (powStrictBound_130           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 0 (by decide)))
        (powStrictBound_130 w (h 3 (by decide)))) (powStrictBound_130           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 0 (by decide)))
        (powStrictBound_130 w (h 3 (by decide)))) (powStrictBound_130           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (powStrictBound_130 w (h 1 (by decide)))
        (powStrictBound_130 w (h 2 (by decide)))) (powStrictBound_130           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [hMatrixIdentity_3] at key
  exact lt_irrefl _ key

theorem qIdentity_28 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (q q' : Fin 3 × Bool) (h : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) (h' : firstPairValuationRatio w (subMemSubmodule a ζ q') < 1) : q = q' := by
  have hw := oneIdentity_464 w ζ hζ
  obtain ⟨h0, h1⟩ := supLeLtOfLtOfLeLt w a ζ hw hs.ne q h
  obtain ⟨h0Impl, h1Impl⟩ := supLeLtOfLtOfLeLt w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hw] at h0 h1 h0Impl h1Impl <;>
    try rfl
  all_goals first
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine mvPolynomialExistsMemEqSup w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem primrecSuccEqZero_34 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (b i))
  show primrecSucc (Finset.univ.sup fun i => S.finsuppStrictBound (b i)) = 0
  rw [hi]
  exact S.hPrimrecSuccEqZero _

theorem primrecSuccEqZero_170 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (h0 : firstPairValuationRatio S.finsuppStrictBound b ≠ 0) : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := by
  have hN : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by
    intro e; apply h0; unfold firstPairValuationRatio; rw [e, div_zero]
  have hM : max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ≠ 0 := by
    intro e; apply h0; unfold firstPairValuationRatio; rw [e, zero_div]
  have hPrimrecSuccIdentity_16 : primrecSucc (max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1))) = 0 := by
    rcases max_choice (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with e | e <;> rw [e] <;> exact S.hPrimrecSuccEqZero _
  unfold firstPairValuationRatio
  rw [div_eq_mul_inv, primrecSuccIdentity hM (inv_ne_zero hN), primrecSuccIdentity_4 hN, hPrimrecSuccIdentity_16, primrecSuccEqZero_34 S b]
  simp

theorem oneStrictBound_86 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : firstPairValuationRatio S.finsuppStrictBound b < 1) : firstPairValuationRatio (S.w d) b < 1 := by
  have hs : AtTopCondition (firstPairValuationRatio (S.w d) b) (firstPairValuationRatio S.finsuppStrictBound b) := maxInProof_111 (fun g => mapEqZeroSize S d g) b
  by_cases h0 : firstPairValuationRatio S.finsuppStrictBound b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : primrecSucc (1 : Γ) = 0 := by simpa using S.hPrimrecSuccEqZero 1
  have hl := withZeroNeZeroIffExistsLt h0 (primrecSuccEqZero_170 S b h0) h1 h
  exact detFinThreeLt hs.symm (AtTopCondition.reflImpl 1) one_ne_zero hl

theorem addIdentity_1282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedCoordinateMinor D a (fun i => y i + φ * D (a i) + e i) k = deletedCoordinateMinor D a y k + deletedCoordinateMinor D a e k := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem succAboveIdentity_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a e k = e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem univBound_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (deletedCoordinateMinor D a e k) ≤
      c * maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
  rw [succAboveIdentity_4]
  have hM : ∀ i s t, w (e i * coordinateWronskian D a s t) ≤
      c * maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem subLePow_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k) ≤ S.finsuppStrictBound 8 * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.finsuppStrictBound (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k =
      4 * deletedCoordinateMinor D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold scaledDifferentialMinor; rw [hcol, addIdentity_1282]; ring
  have hbdImpl := univBound_13 D S.finsuppStrictBound b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.finsuppStrictBound 2) k hφ'
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, h8Impl, mul_assoc]
  refine mul_le_mul_right (hbdImpl.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : maxCoordinateValuation S.finsuppStrictBound b = 0
  · simp [h0]
  · apply le_of_eq
    unfold maxWronskianRatio
    rw [show maxCoordinateValuation S.finsuppStrictBound b ^ 3 = maxCoordinateValuation S.finsuppStrictBound b ^ 2 * maxCoordinateValuation S.finsuppStrictBound b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem maxIdentity_237 {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, logLeNatAbs (max (f i) c) = logLeNatAbs (max (g i) c)) :
    logLeNatAbs (max (s.sup f) c) = logLeNatAbs (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (maxIff.mp m).2
    rw [e, e, maxIdentity_21 (n _) (n _), maxIdentity_21 (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem maxIdentity_220 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam k b)) c) = logLeNatAbs (max (derivativeInProof_2 D w' δ' (equivPermLam k b)) c)) :
    logLeNatAbs (max (univSup_4 D w δ b) c) = logLeNatAbs (max (univSup_4 D w' δ' b) c) :=
  maxIdentity_237 _ _ _ hc fun k _ => h k

theorem primrecSuccEqZero_46 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) : primrecSucc (maxCoordinateValuation S.finsuppStrictBound c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.finsuppStrictBound (c i)
  unfold maxCoordinateValuation; rw [e]; exact S.hPrimrecSuccEqZero _

theorem mapZeroMapNeZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = maxCoordinateValuation (S.w d) c) : S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
  have hs := detFinThree (mapEqZeroSize S d) c
  by_cases h0 : c i = 0
  · have e : maxCoordinateValuation (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.finsuppStrictBound (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have hDetFinThree_24 : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ i)) zero_le)
  refine aEqB_16 n0 hDetFinThree_24 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.hPrimrecSuccEqZero, primrecSuccEqZero_46]

theorem maxIdentity_245 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have hvImpl : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at hvImpl
      exact (mul_le_mul_right hvImpl r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at hvImpl
      exact (mul_le_mul_right hvImpl r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem maxIdentity_105 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem maxIdentity_256 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (dualNumberDir toOverBaseChange : F)
    (h : maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (dualNumberDir - toOverBaseChange) ≤ x0) :
    logLeNatAbs (max (maxCoordinateValuation (S.w d) c * S.w d dualNumberDir) x0) = logLeNatAbs (max (maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound toOverBaseChange) x0) := by
  rw [maxIdentity_194 ((detFinThree (mapEqZeroSize S d) c).mul (mapEqZeroSize S d dualNumberDir)),
    maxIdentity_245 S.finsuppStrictBound dualNumberDir toOverBaseChange _ x0 h]

theorem maxIdentity_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = maxCoordinateValuation (S.w d) c ↔ S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c)
    (t2 : S.w d (c 2) = maxCoordinateValuation (S.w d) c ↔ S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c)
    (hA : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤ x0)
    (hB : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤ x0)
    (hB' : S.finsuppStrictBound (c 0) ≠ maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 2) ≠ maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) c) x0) = logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 c) x0) := by
  unfold derivativeInProof_2
  by_cases e0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact maxIdentity_256 S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact maxIdentity_256 S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact maxIdentity_256 S d c x0 _ _ (hB' e0 e2)

theorem maxIdentity_187 (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem powEqAdd_23 {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem addLeMax_50 {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← maxIdentity_187, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem equivPermLeMax_15 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c =
      (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0) / c 0 ^ 7 := by
    unfold equivPerm_6; rw [← powEqAdd_23]; ring
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    rw [mul_assoc]; exact subLePow_10 S d c 0
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0)) / maxCoordinateValuation S.finsuppStrictBound c ^ 7)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c *
          max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 0) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) / maxCoordinateValuation S.finsuppStrictBound c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have e7Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 7 = maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), e7Impl]
        ac_rfl

theorem equivPermLeMax_14 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c = c 0 ^ 7 *
      ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold equivPerm_8; rw [← powEqAdd_23]; ring
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤
      S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    rw [mul_assoc]; exact subLePow_10 S d c 2
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  have h0 : S.finsuppStrictBound (c 0) ≤ maxCoordinateValuation S.finsuppStrictBound c :=
    Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound (c 0) ^ 7 * S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c *
          max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hPowEqPowLePowRight_27 : maxCoordinateValuation S.finsuppStrictBound c ^ 14 =
            maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hPowEqPowLePowRight_27]
        ac_rfl

theorem univEqMax_2 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem finCasesAcRflEq_2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat, maxCoordinateValuation, univEqMax_2] <;> ac_rfl


theorem jDistinct_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = maxCoordinateValuation w a) :
    ∃ j, j ≠ k ∧ w (a j) = maxCoordinateValuation w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < maxCoordinateValuation w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < maxCoordinateValuation w a ^ 8 → w y < maxCoordinateValuation w a ^ 8 → w t < maxCoordinateValuation w a ^ 8 →
      w (x + y - t) < maxCoordinateValuation w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have hKEqFinCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hKEqFinCases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem existsMemEqSupUnivEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (existsDenCast : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < maxCoordinateValuation w a) :
    w (a k) = maxCoordinateValuation w a ∧ w (a l) = maxCoordinateValuation w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = maxCoordinateValuation w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := jDistinct_2 w a heq t ht'
  have mem : ∀ m, w (a m) = maxCoordinateValuation w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem ltOfLtOfLeZeroLtIffLt_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have h0 : 0 < maxCoordinateValuation w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [firstPairValuationRatio, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem iffClsValuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : firstPairValuationRatio S.finsuppStrictBound c < 1)
    (j : Fin 4) : S.w d (c j) = maxCoordinateValuation (S.w d) c ↔ S.finsuppStrictBound (c j) = maxCoordinateValuation S.finsuppStrictBound c := by
  have cls : ∀ v : Valuation F Γ, firstPairValuationRatio v c < 1 →
      v (c 0) < maxCoordinateValuation v c ∧ v (c 1) < maxCoordinateValuation v c ∧ v (c 2) = maxCoordinateValuation v c ∧ v (c 3) = maxCoordinateValuation v c := by
    intro v hvImpl
    obtain ⟨analyticAtInProof, l1⟩ := ltOfLtOfLeZeroLtIffLt_2 v c hb hvImpl
    obtain ⟨e2, e3Impl⟩ := existsMemEqSupUnivEq v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact analyticAtInProof
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨analyticAtInProof, l1, e2, e3Impl⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (oneStrictBound_86 S d c h)
  obtain ⟨b0Impl, b1Impl, b2Impl, b3Impl⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e b0Impl.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e b1Impl.ne⟩
  · exact ⟨fun _ => b2Impl, fun _ => a2⟩
  · exact ⟨fun _ => b3Impl, fun _ => a3⟩

theorem iffKeyFinCases {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : firstPairValuationRatio S.finsuppStrictBound c < 1)
    (k i : Fin 4) :
    S.w d (equivPermLam k c i) = maxCoordinateValuation (S.w d) (equivPermLam k c) ↔ S.finsuppStrictBound (equivPermLam k c i) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) := by
  rw [finCasesAcRflEq_2, finCasesAcRflEq_2]
  have key := iffClsValuation S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem addIdentity_780 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedCoordinateMinor D a (fun i => y i + φ * D (a i) + e i) k = deletedCoordinateMinor D a y k + deletedCoordinateMinor D a e k := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem succAboveIdentity_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a e k = e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem subLeMax_17 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k) ≤ S.finsuppStrictBound 8 * max (max
      (S.finsuppStrictBound (b (k.succAbove 2)) * S.finsuppStrictBound (coordinateWronskian D b (k.succAbove 0) (k.succAbove 1)))
      (S.finsuppStrictBound (b (k.succAbove 1)) * S.finsuppStrictBound (coordinateWronskian D b (k.succAbove 0) (k.succAbove 2))))
      (S.finsuppStrictBound (b (k.succAbove 0)) * S.finsuppStrictBound (coordinateWronskian D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.finsuppStrictBound (e i) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k = 4 * deletedCoordinateMinor D b e k := by
    unfold scaledDifferentialMinor; rw [hcol, addIdentity_780]; ring
  have term : ∀ i s t, S.finsuppStrictBound (e i * coordinateWronskian D b s t) ≤
      S.finsuppStrictBound 2 * (S.finsuppStrictBound (b i) * S.finsuppStrictBound (coordinateWronskian D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, succAboveIdentity_8]
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  rw [h8Impl, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace MaxMaxMaxCommPosbTheory

theorem maxIdentity_140 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (dualNumberDir toOverBaseChange : F) (h : maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (dualNumberDir - toOverBaseChange) ≤ x0 ∨ S.finsuppStrictBound (dualNumberDir - toOverBaseChange) < S.finsuppStrictBound toOverBaseChange) :
    logLeNatAbs (max (maxCoordinateValuation (S.w d) c * S.w d dualNumberDir) x0) = logLeNatAbs (max (maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound toOverBaseChange) x0) := by
  rw [maxIdentity_194 ((detFinThree (mapEqZeroSize S d) c).mul (mapEqZeroSize S d dualNumberDir))]
  rcases h with h | h
  · rw [maxIdentity_245 S.finsuppStrictBound dualNumberDir toOverBaseChange _ x0 h]
  · rw [maxIdentity_105 S.finsuppStrictBound dualNumberDir toOverBaseChange _ x0 h]

theorem maxIdentity_246 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤ x0 ∨
        S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) < S.finsuppStrictBound (equivPerm_6 D S.δ0 c))
    (hB : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤ x0 ∨
        S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) < S.finsuppStrictBound (equivPerm_8 D S.δ0 c))
    (hB' : S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] - equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.finsuppStrictBound (equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (detFinThree_19 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D S.δ0 c - equivPerm_8 D S.δ0 c) ≤ x0)
    (detFinThree_25 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D S.δ0 c - equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (detFinThree_27 : S.finsuppStrictBound (c 0) < maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c →
      S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c →
      maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D S.δ0 c - equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) c) x0) = logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 c) x0) := by
  have aMemIntermediateField_2 : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ maxCoordinateValuation v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold derivativeInProof_2
  by_cases d0 : S.w d (c 0) = maxCoordinateValuation (S.w d) c
  · have a0 := mapZeroMapNeZeroEq S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact maxIdentity_140 S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = maxCoordinateValuation (S.w d) c
  · have a2 := mapZeroMapNeZeroEq S d c 2 d2
    rw [if_pos d2, maxIdentity_140 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c
    · rw [if_pos a0, maxIdentity_245 S.finsuppStrictBound _ _ _ x0 (detFinThree_19 a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := existsMemEqSupUnivEq (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (aMemIntermediateField_2 _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (aMemIntermediateField_2 _ 2) d2
    · exact absurd rfl h3
  have a1 := mapZeroMapNeZeroEq S d c 1 d1
  have a3 := mapZeroMapNeZeroEq S d c 3 d3
  rw [maxIdentity_140 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [if_pos a0, maxIdentity_245 S.finsuppStrictBound _ _ _ x0 (detFinThree_25 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c
  · rw [if_pos a2,
      maxIdentity_245 S.finsuppStrictBound _ _ _ x0 (detFinThree_27 (lt_of_le_of_ne (aMemIntermediateField_2 _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem univIdentity_108 {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem univIdentityUnfoldEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    maxCoordinateValuation w (c ∘ σ) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (c ∘ σ) = maxWronskianRatio D w c := by
  have h1 : maxCoordinateValuation w (c ∘ σ) = maxCoordinateValuation w c :=
    univIdentity_108 σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold maxWronskianRatio
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact univIdentity_108 _ hs (fun q => w (coordinateWronskian D c q.1 q.2))

theorem unfoldUnivIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (scaledDifferentialMinor D δ (c ∘ σ) k) = w (scaledDifferentialMinor D δ c (σ k))) :
    maxScaledMinorRatio D w δ (c ∘ σ) = maxScaledMinorRatio D w δ c := by
  unfold maxScaledMinorRatio
  have h1 := (univIdentityUnfoldEq_2 D w c σ hσ).1
  have : scaledMinorValuationRatio D w δ (c ∘ σ) = fun k => scaledMinorValuationRatio D w δ c (σ k) := by
    funext k
    simp only [scaledMinorValuationRatio, h1, hm]
  rw [this]
  exact univIdentity_108 σ hσ (scaledMinorValuationRatio D w δ c)

theorem valuationMapNegEq_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem mulSelfEqMulSelfIffFinCasesEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (scaledDifferentialMinor D δ (c ∘ σ) k) = w (scaledDifferentialMinor D δ c (σ k)) := by
  apply valuationMapNegEq_4
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem matrixDetFinThreeEq_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ ![c 0, c 2, c 1, c 3] 0 = -scaledDifferentialMinor D δ c 0 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem equivPermIdentity_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (equivPermLam k c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (equivPermLam k c) = maxScaledMinorRatio D w δ c) ∧
    maxCoordinateValuation w ![c 0, c 2, c 1, c 3] = maxCoordinateValuation w c ∧ maxWronskianRatio D w ![c 0, c 2, c 1, c 3] = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ ![c 0, c 2, c 1, c 3] = maxScaledMinorRatio D w δ c ∧ equivPerm_6 D δ ![c 0, c 2, c 1, c 3] = equivPerm_6 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, equivPermLam k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      equivPermLam k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have hallImpl : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      maxCoordinateValuation w (c ∘ σ) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (c ∘ σ) = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ (c ∘ σ) = maxScaledMinorRatio D w δ c :=
    fun σ hσ => ⟨(univIdentityUnfoldEq_2 D w c σ (hsurj σ hσ)).1,
      (univIdentityUnfoldEq_2 D w c σ (hsurj σ hσ)).2,
      unfoldUnivIdentityEq D w δ c σ (hsurj σ hσ) (mulSelfEqMulSelfIffFinCasesEq D w δ c σ hσ)⟩
  have hMulMemAdjoin : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := hallImpl ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← hMulMemAdjoin] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact hallImpl σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold equivPerm_6
    rw [matrixDetFinThreeEq_15]
    simp only [coordinateWronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem maxLeX0 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ x0) :
    S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c k ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c :=
    Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem equivPermBound_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ x0) :
    (S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤ x0) ∧
    (S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤ x0) ∧
    (S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c → maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      equivPerm_8 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (equivPermLeMax_15 S d c h0).trans (maxLeX0 S c 0 x0 h),
    fun h2 => (equivPermLeMax_14 S d c h2).trans (maxLeX0 S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c
  have h2' : S.finsuppStrictBound (![c 0, c 2, c 1, c 3] 2) = maxCoordinateValuation S.finsuppStrictBound ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := equivPermLeMax_14 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem powIdentity_478 {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 e3Impl : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {invPosCastPosLt addIdentity_62 nonnegativeIdentity_3 hNonnegativeEqKey hNonnegativeEqLeMaxRight m0 prodEqMul H y K G : F}
    (hPowBound_94 : invPosCastPosLt = a0 * d1 - a1 * d0) (hAddIdentityBound : addIdentity_62 = a0 * d3 - a3 * d0)
    (coprimeInProof_18 : nonnegativeIdentity_3 = a1 * d2 - a2 * d1) (hPowBound_90 : hNonnegativeEqKey = a1 * d3 - a3 * d1)
    (hPowBound_93 : hNonnegativeEqLeMaxRight = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (e3Impl * nonnegativeIdentity_3 - e2 * hNonnegativeEqKey + e1 * hNonnegativeEqLeMaxRight))
    (hm2Impl : prodEqMul = 4 * (e3Impl * invPosCastPosLt - e1 * addIdentity_62 + e0 * hNonnegativeEqKey))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * e3Impl - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * prodEqMul ^ 2 + hNonnegativeEqKey * (a2 ^ 8 * a3 * invPosCastPosLt + (a0 ^ 8 - a1 ^ 8) * a0 * hNonnegativeEqKey)) =
      2 * (a2 ^ 7 * m0 * (H - y) * hNonnegativeEqKey + H * y * hNonnegativeEqKey ^ 2 - (K + G) * hNonnegativeEqKey ^ 2) -
        H ^ 2 * hNonnegativeEqKey ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * prodEqMul = (H - y) * hNonnegativeEqKey := by
    subst hPowBound_94 hAddIdentityBound coprimeInProof_18 hPowBound_90 hPowBound_93 hm0 hm2Impl hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * e3Impl - 4 * d3 * e1) * h0 +
      (-4 * a1 * e3Impl + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * hNonnegativeEqLeMaxRight - a0 ^ 7 * a2 ^ 8 * a3 * invPosCastPosLt -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * hNonnegativeEqKey = -K * hNonnegativeEqKey := by
    subst hPowBound_94 hPowBound_90 hPowBound_93 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have addBound : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * prodEqMul - (H - y) * hNonnegativeEqKey) * r1 + hNonnegativeEqKey * r2 +
    (-hNonnegativeEqKey ^ 2) * addBound

theorem equivPermLeMax_12 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (h0 : w (c 0) = maxCoordinateValuation w c) (h2' : w (c 2) = maxCoordinateValuation w c) :
    maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ c) ≤ w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hNpos : (0 : Γ) < maxCoordinateValuation w c := zero_lt_iff.mpr inlInr
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have e : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
      unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    have h1 : w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (scaledDifferentialMinor D δ c k) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    intro k
    have h1 : scaledMinorValuationRatio D w δ c k ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)
    have e : w (scaledDifferentialMinor D δ c k) = scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : scaledDifferentialMinor D δ c 0 = 4 * (δ (c 3) * coordinateWronskian D c 1 2 - δ (c 2) * coordinateWronskian D c 1 3 +
      δ (c 1) * coordinateWronskian D c 2 3) := by
    unfold scaledDifferentialMinor; rw [succAboveIdentity_8]; rfl
  have hm2Impl : scaledDifferentialMinor D δ c 2 = 4 * (δ (c 3) * coordinateWronskian D c 0 1 - δ (c 1) * coordinateWronskian D c 0 3 +
      δ (c 0) * coordinateWronskian D c 1 3) := by
    unfold scaledDifferentialMinor; rw [succAboveIdentity_8]; rfl
  obtain ⟨H, differentiableOnBall_4⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, distInProof_13⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', hIntermediateFieldNonneg⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, differentiableAtInProof_33⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := powIdentity_478 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (invPosCastPosLt := coordinateWronskian D c 0 1)
    (addIdentity_62 := coordinateWronskian D c 0 3) (nonnegativeIdentity_3 := coordinateWronskian D c 1 2) (hNonnegativeEqKey := coordinateWronskian D c 1 3) (hNonnegativeEqLeMaxRight := coordinateWronskian D c 2 3)
    rfl rfl rfl rfl rfl hm0 hm2Impl differentiableOnBall_4 distInProof_13 hIntermediateFieldNonneg differentiableAtInProof_33
  have boundedDegree_138 : w H ≤ w 2 * maxCoordinateValuation w c ^ 8 := by rw [differentiableOnBall_4]; exact (hR K F w δ h2 hap).1 c heq
  have b4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have aclInProof : ∀ i, w (c i ^ 8) ≤ maxCoordinateValuation w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have e8 : maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 := by rw [← pow_add]
  have hPowEqPowAdd_2 : maxCoordinateValuation w c ^ 16 = maxCoordinateValuation w c ^ 8 * maxCoordinateValuation w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (b4Impl 0) (b4Impl 3)) (b4Impl 1)) (b4Impl 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := w.map_sub_le (b4Impl 0) (b4Impl 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := w.map_sub_le (b4Impl 0) (b4Impl 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ maxCoordinateValuation w c ^ 8 := by
    rw [map_mul, e8]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ maxCoordinateValuation w c ^ 8 := by
    rw [distInProof_13]
    refine w.map_add_le hPQ ?_
    rw [map_mul, e8]; exact mul_le_mul' hS (b4Impl 3)
  have aevalPderiv_5 : w K' ≤ maxCoordinateValuation w c ^ 16 := by
    rw [hIntermediateFieldNonneg, map_mul, hPowEqPowAdd_2]
    exact mul_le_mul' (w.map_sub_le (aclInProof 0) (aclInProof 1)) (w.map_sub_le (aclInProof 0) (aclInProof 2))
  have hBaseMembership : w G ≤ maxCoordinateValuation w c ^ 16 := by
    rw [differentiableAtInProof_33]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hPowEqPowAdd_2]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, e8]; exact mul_le_mul' hS (b4Impl 3)
      · rw [map_mul, e8]; exact mul_le_mul' (b4Impl 0) (w.map_add_le (b4Impl 1) (b4Impl 2))
    · rw [map_mul, hPowEqPowAdd_2]; exact mul_le_mul' (aclInProof 3) hyb
  have realInProof_55 : w H ≤ maxCoordinateValuation w c ^ 8 := boundedDegree_138.trans (mul_le_of_le_one_left' h21)
  have polynomialEval_20 : w (H - y) ≤ maxCoordinateValuation w c ^ 8 := w.map_sub_le realInProof_55 hyb
  have hKG : w (K' + G) ≤ maxCoordinateValuation w c ^ 16 := w.map_add_le aevalPderiv_5 hBaseMembership
  have hU : w (c 2 ^ 7 * scaledDifferentialMinor D δ c 0) ≤
      maxCoordinateValuation w c ^ 7 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (coordinateWronskian D c 1 3 ^ 2) ≤ (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 + H * y * coordinateWronskian D c 1 3 ^ 2 -
      (K' + G) * coordinateWronskian D c 1 3 ^ 2) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU polynomialEval_20) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' realInProof_55 hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 + H * y * coordinateWronskian D c 1 3 ^ 2 -
      (K' + G) * coordinateWronskian D c 1 3 ^ 2) - H ^ 2 * coordinateWronskian D c 1 3 ^ 2) ≤
      w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (coordinateWronskian D c 1 3 ^ 2)
          ≤ (w 2 * maxCoordinateValuation w c ^ 8) ^ 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' boundedDegree_138 2) hp2
        _ = w 2 * (w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : equivPerm_6 D δ c - equivPerm_8 D δ c = (2 * (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 +
      H * y * coordinateWronskian D c 1 3 ^ 2 - (K' + G) * coordinateWronskian D c 1 3 ^ 2) - H ^ 2 * coordinateWronskian D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold equivPerm_6 equivPerm_8 eighthPowerDifference
    rw [div_sub_div _ _ (pow_ne_zero 7 (hNeInProof 0)) (pow_ne_zero 14 (hNeInProof 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos hNpos 7) (pow_pos hNpos 14))]
  calc maxCoordinateValuation w c * w (2 * (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 * (H - y) * coordinateWronskian D c 1 3 +
        H * y * coordinateWronskian D c 1 3 ^ 2 - (K' + G) * coordinateWronskian D c 1 3 ^ 2) - H ^ 2 * coordinateWronskian D c 1 3 ^ 2)
      ≤ maxCoordinateValuation w c * (w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * (maxCoordinateValuation w c ^ 7 * maxCoordinateValuation w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powEqAddIdentity_2 {F : Type} [Field F] (x0 x1 x2Impl powBoundInProof_2 m1 prodEqMul H invPosCastPosLt hNonnegativeEqKey_2 addIdentity_62 hNonnegativeEqKey hNonnegativeEqLeMaxRight : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2Impl ≠ 0) (h3 : powBoundInProof_2 ≠ 0)
    (hR0Impl : x0 ^ 7 * addIdentity_62 = x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight)
    (hQ1Impl : x0 ^ 7 * powBoundInProof_2 * invPosCastPosLt = x1 * x2Impl ^ 7 * hNonnegativeEqLeMaxRight - (x0 ^ 8 - x1 ^ 8) * hNonnegativeEqKey)
    (hQ2Impl : x0 ^ 7 * powBoundInProof_2 * hNonnegativeEqKey_2 = x2Impl * x1 ^ 7 * hNonnegativeEqKey - (x0 ^ 8 - x2Impl ^ 8) * hNonnegativeEqLeMaxRight)
    (hM : x1 ^ 7 * prodEqMul + x2Impl ^ 7 * m1 = H * addIdentity_62) :
    (x0 ^ 7 * prodEqMul ^ 2 + hNonnegativeEqKey * (x2Impl ^ 8 * powBoundInProof_2 * invPosCastPosLt + (x0 ^ 8 - x1 ^ 8) * x0 * hNonnegativeEqKey)) / x2Impl ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + hNonnegativeEqLeMaxRight * (x1 ^ 8 * powBoundInProof_2 * hNonnegativeEqKey_2 + (x0 ^ 8 - x2Impl ^ 8) * x0 * hNonnegativeEqLeMaxRight)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - x2Impl ^ 8)) * addIdentity_62 * (x2Impl ^ 7 * hNonnegativeEqLeMaxRight - x1 ^ 7 * hNonnegativeEqKey) +
        2 * H * (prodEqMul * hNonnegativeEqKey * x1 ^ 14 - m1 * hNonnegativeEqLeMaxRight * x2Impl ^ 14)) / (x1 ^ 14 * x2Impl ^ 14) := by
  have e1 : m1 = (H * addIdentity_62 - x1 ^ 7 * prodEqMul) / x2Impl ^ 7 := by
    field_simp
    linear_combination hM
  have hMulIdentity_32 : addIdentity_62 = (x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight) / x0 ^ 7 := by
    field_simp
    linear_combination hR0Impl
  have hPermIdentity : invPosCastPosLt = (x1 * x2Impl ^ 7 * hNonnegativeEqLeMaxRight - (x0 ^ 8 - x1 ^ 8) * hNonnegativeEqKey) / (x0 ^ 7 * powBoundInProof_2) := by
    field_simp
    linear_combination hQ1Impl
  have hPowEqLinearCombination : hNonnegativeEqKey_2 = (x2Impl * x1 ^ 7 * hNonnegativeEqKey - (x0 ^ 8 - x2Impl ^ 8) * hNonnegativeEqLeMaxRight) / (x0 ^ 7 * powBoundInProof_2) := by
    field_simp
    linear_combination hQ2Impl
  subst e1
  subst hMulIdentity_32
  subst hPermIdentity
  subst hPowEqLinearCombination
  field_simp
  ring

theorem mulBoundInProof_307 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem powBoundInProof_1021 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem equivPermLeMax_5 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (h0 : w (c 0) < maxCoordinateValuation w c) (h1 : w (c 1) = maxCoordinateValuation w c)
    (h2' : w (c 2) = maxCoordinateValuation w c) :
    maxCoordinateValuation w c * w (equivPerm_8 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (hNeInProof 1)
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hc4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => powBoundInProof_1021 w (hci i) 4
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
      simp only [maxWronskianRatio]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    intro k
    have h : scaledMinorValuationRatio D w δ c k ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)
    have e : scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 = w (scaledDifferentialMinor D δ c k) := by
      simp only [scaledMinorValuationRatio]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have hMonoIdentity_14 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  have hR0Impl : c 0 ^ 7 * coordinateWronskian D c 0 3 = c 1 ^ 7 * coordinateWronskian D c 1 3 + c 2 ^ 7 * coordinateWronskian D c 2 3 := by
    simp only [coordinateWronskian]
    linear_combination D (c 3) * heq - c 3 * hMonoIdentity_14
  have hQ1Impl : c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 =
      c 1 * c 2 ^ 7 * coordinateWronskian D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * coordinateWronskian D c 1 3 := by
    simp only [coordinateWronskian]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * hMonoIdentity_14
  have hQ2Impl : c 0 ^ 7 * c 3 * coordinateWronskian D c 0 2 =
      c 2 * c 1 ^ 7 * coordinateWronskian D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * coordinateWronskian D c 2 3 := by
    simp only [coordinateWronskian]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * hMonoIdentity_14
  have hM : c 1 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 0 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * hMonoIdentity_14
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have arithmeticAllDegreesForm := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at arithmeticAllDegreesForm
  have key : equivPerm_8 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : equivPerm_8 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDifferentialMinor D δ c 1 ^ 2 + coordinateWronskian D c 2 3 *
        (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + coordinateWronskian D c 1 3 *
        (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * coordinateWronskian D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact powEqAddIdentity_2 (c 0) (c 1) (c 2) (c 3) (scaledDifferentialMinor D δ c 1) (scaledDifferentialMinor D δ c 2) H (coordinateWronskian D c 0 1)
      (coordinateWronskian D c 0 2) (coordinateWronskian D c 0 3) (coordinateWronskian D c 1 3) (coordinateWronskian D c 2 3) (hNeInProof 0) (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
      hR0Impl hQ1Impl hQ2Impl hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at arithmeticAllDegreesForm
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize hNdImpl : maxCoordinateValuation w c = N at *
  generalize argumentInProof : max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) = T at *
  generalize hNatDegreeLeN : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hNatDegreeLeN_2 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize differentiableAtInProof_33 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := hNatDegreeLeN ▸ w.map_sub_le (hc4Impl 0) (hc4Impl 1)
  have hQ : w Q ≤ N ^ 4 := hNatDegreeLeN_2 ▸ w.map_sub_le (hc4Impl 0) (hc4Impl 2)
  have hG : w G ≤ N ^ 4 :=
    differentiableAtInProof_33 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hc4Impl 0) (hc4Impl 3)) (hc4Impl 1)) (hc4Impl 2)
  have hYbEqLam : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((mulBoundInProof_307 w hP hQ).trans_eq (by rw [← pow_add]))
      ((mulBoundInProof_307 w hG (hc4Impl 3)).trans_eq (by rw [← pow_add]))
  generalize differentiableOnBall_3 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := arithmeticAllDegreesForm
  have boundedDegree_138 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' hEquivEqBy)) hYbEqLam
  have hZImpl : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_307 w (mulBoundInProof_307 w (mulBoundInProof_307 w hP hQ) hG) (hc4Impl 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (mulBoundInProof_307 w hYbEqLam (powBoundInProof_1021 w (hc4Impl 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (mulBoundInProof_307 w (mulBoundInProof_307 w hP hQ)
        (w.map_add_le (mulBoundInProof_307 w (hc4Impl 1) hQ) (mulBoundInProof_307 w (hc4Impl 2) hP))).trans_eq
        (by simp only [← pow_add])
    have a4Impl : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_307 w (mulBoundInProof_307 w (mulBoundInProof_307 w
        (mulBoundInProof_307 w hEquivEqBy hP) hQ) (hc4Impl 1)) (hc4Impl 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) a4Impl
  have hPowEqBy_788 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := powBoundInProof_1021 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            mulBoundInProof_307 w (mulBoundInProof_307 w le_rfl hr) hYbEqLam
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · exact mulBoundInProof_307 w le_rfl hZImpl
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (mulBoundInProof_307 w (mulBoundInProof_307 w hPowEqBy_788 (hplImpl 0 3))
        (w.map_sub_le (mulBoundInProof_307 w (powBoundInProof_1021 w (hci 2) 7) (hplImpl 2 3))
          (mulBoundInProof_307 w (powBoundInProof_1021 w (hci 1) 7) (hplImpl 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (mulBoundInProof_307 w (mulBoundInProof_307 w le_rfl boundedDegree_138)
        (w.map_sub_le
          (mulBoundInProof_307 w (mulBoundInProof_307 w (hmi 2) (hplImpl 1 3))
            (powBoundInProof_1021 w (hci 1) 14))
          (mulBoundInProof_307 w (mulBoundInProof_307 w (hmi 1) (hplImpl 2 3))
            (powBoundInProof_1021 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem submoduleIdentity_240 {F : Type} [Field F] [CharZero F] (a b s ρ p submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F)
    (hab : a + b = s * p) (hs : s = ρ - (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ^ 2 / 2)
    (h1 : submoduleInProof_24 ^ 2 + InlIdentityReprCondition ^ 2 = uniformPointsIffValuationSubring ^ 2 + IsOpenConvexCondition ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (submoduleInProof_24 ^ 2 - uniformPointsIffValuationSubring ^ 2) * (IsOpenConvexCondition ^ 2 - submoduleInProof_24 ^ 2)) =
      2 * (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
        p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) -
        p ^ 2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition +
          ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
          (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
          2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * submoduleInProof_24 ^ 2 - 4 * p * submoduleInProof_24 * uniformPointsIffValuationSubring - 4 * p * submoduleInProof_24 * IsOpenConvexCondition +
      4 * p * submoduleInProof_24 * InlIdentityReprCondition + p * uniformPointsIffValuationSubring ^ 2 + 4 * p * uniformPointsIffValuationSubring * IsOpenConvexCondition - 4 * p * uniformPointsIffValuationSubring * InlIdentityReprCondition + p * IsOpenConvexCondition ^ 2 -
      4 * p * IsOpenConvexCondition * InlIdentityReprCondition + 7 * p * InlIdentityReprCondition ^ 2) / 4) * h1

theorem powIdentity_745 {F : Type} [Field F] [CharZero F]
    (x0 x1 x2Impl powBoundInProof_2 d0 d1 d2 d3 g0Impl g1 g2 continuousLinearMapInProof m0 prodEqMul ρ : F)
    (h1 : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (h2 : x0 ^ 7 * d0 + powBoundInProof_2 ^ 7 * d3 = x1 ^ 7 * d1 + x2Impl ^ 7 * d2)
    (hm0 : m0 = 4 * (continuousLinearMapInProof * (x1 * d2 - x2Impl * d1) - g2 * (x1 * d3 - powBoundInProof_2 * d1) +
      g1 * (x2Impl * d3 - powBoundInProof_2 * d2)))
    (hm2Impl : prodEqMul = 4 * (continuousLinearMapInProof * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - powBoundInProof_2 * d0) +
      g0Impl * (x1 * d3 - powBoundInProof_2 * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * g0Impl + powBoundInProof_2 ^ 7 * continuousLinearMapInProof - x1 ^ 7 * g1 - x2Impl ^ 7 * g2) +
      (x0 ^ 4 + powBoundInProof_2 ^ 4 - x1 ^ 4 - x2Impl ^ 4) ^ 2 / 2) :
    x2Impl ^ 14 * (m0 ^ 2 + x1 * x2Impl * (x1 * d3 - powBoundInProof_2 * d1) * (x2Impl * d3 - powBoundInProof_2 * d2)) -
      x0 ^ 7 * (x0 ^ 7 * prodEqMul ^ 2 + (x1 * d3 - powBoundInProof_2 * d1) * (x2Impl ^ 8 * powBoundInProof_2 * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - powBoundInProof_2 * d1))) =
      2 * ((x2Impl ^ 7 * m0) * (x1 * d3 - powBoundInProof_2 * d1) * ρ - (x2Impl ^ 7 * m0) * (x1 * d3 -
          powBoundInProof_2 * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) + ((x0 ^ 4) + (powBoundInProof_2 ^ 4) -
          (x1 ^ 4) - (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4)) +
        (x1 * d3 - powBoundInProof_2 * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) + ((x0 ^ 4) +
            (powBoundInProof_2 ^ 4) - (x1 ^ 4) - (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4)) -
        (x1 * d3 - powBoundInProof_2 * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (x2Impl ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) * ((x0 ^ 4) + (powBoundInProof_2 ^ 4) - (x1 ^ 4) -
            (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) + ((x0 ^ 4) + (powBoundInProof_2 ^ 4) - (x1 ^ 4) -
              (x2Impl ^ 4)) * (powBoundInProof_2 ^ 4)) * (powBoundInProof_2 ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (x2Impl ^ 4) +
              ((x0 ^ 4) - (x2Impl ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (x2Impl ^ 4)) * (x1 ^ 4) * (x2Impl ^ 4))) -
      (x1 * d3 - powBoundInProof_2 * d1) ^ 2 * ρ ^ 2 := by
  have hab : x2Impl ^ 7 * m0 + x0 ^ 7 * prodEqMul =
      4 * (x0 ^ 7 * g0Impl + powBoundInProof_2 ^ 7 * continuousLinearMapInProof - x1 ^ 7 * g1 - x2Impl ^ 7 * g2) * (x1 * d3 - powBoundInProof_2 * d1) := by
    subst hm0 hm2Impl
    linear_combination 4 * (g1 * powBoundInProof_2 - continuousLinearMapInProof * x1) * h2 + 4 * (d1 * continuousLinearMapInProof - d3 * g1) * h1
  have hq : x1 * x2Impl ^ 15 * (x2Impl * d3 - powBoundInProof_2 * d2) - x0 ^ 7 * x2Impl ^ 8 * powBoundInProof_2 * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - powBoundInProof_2 * d1) =
      (x1 * d3 - powBoundInProof_2 * d1) * (x0 ^ 8 - x1 ^ 8) * (x2Impl ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * x2Impl ^ 8 * powBoundInProof_2) * h2 - (d3 * x1 * x2Impl ^ 8) * h1
  have h1Impl : (x0 ^ 4) ^ 2 + (powBoundInProof_2 ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (x2Impl ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * g0Impl + powBoundInProof_2 ^ 7 * continuousLinearMapInProof - x1 ^ 7 * g1 - x2Impl ^ 7 * g2) =
      ρ - (x0 ^ 4 + powBoundInProof_2 ^ 4 - x1 ^ 4 - x2Impl ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← submoduleIdentity_240 _ _ _ ρ _ _ _ _ _ hab hs h1Impl]
  linear_combination (x1 * d3 - powBoundInProof_2 * d1) * hq

theorem submoduleLeMax_4 {F : Type} [Field F] (w : Valuation F Γ) (submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F)
    (h : submoduleInProof_24 ^ 2 + InlIdentityReprCondition ^ 2 = uniformPointsIffValuationSubring ^ 2 + IsOpenConvexCondition ^ 2) (h0 : w submoduleInProof_24 ≤ 1) (h2 : w IsOpenConvexCondition ≤ 1) (h3 : w InlIdentityReprCondition ≤ 1) :
    w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ max (w (submoduleInProof_24 - uniformPointsIffValuationSubring)) (w 2) := by
  have key : (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ^ 2 =
      2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := lt_of_le_of_lt zero_le hc
  have hP : w (submoduleInProof_24 - uniformPointsIffValuationSubring) < w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (submoduleInProof_24 - IsOpenConvexCondition) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) ≤
      w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤
      w 2 * w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have h2InProof_5 : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr h2InProof_5)

theorem ltTrichotomyExfalsoEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have hvImpl : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hvImpl]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem mulLeM_7 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem mulLeM_10 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact mulLeM_7 w hy hx

theorem submoduleInProof_613 {F : Type} [Field F] (w : Valuation F Γ) (a p ρ submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w submoduleInProof_24 ≤ 1) (h1 : w uniformPointsIffValuationSubring ≤ 1)
    (h2 : w IsOpenConvexCondition ≤ 1) (h3 : w InlIdentityReprCondition ≤ 1) (hP : w (submoduleInProof_24 - uniformPointsIffValuationSubring) ≤ M) (he : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ M)
    (hMBound_9 : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
          p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) -
          p ^ 2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring -
              IsOpenConvexCondition) * InlIdentityReprCondition +
            ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
            (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
            2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := hMBound_9.trans hM
  have hP1 : w (submoduleInProof_24 - uniformPointsIffValuationSubring) ≤ 1 := hP.trans hM
  have hR : w (submoduleInProof_24 - IsOpenConvexCondition) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) ≤ 1 := he.trans hM
  have hPR : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition)) ≤ M := mulLeM_7 w hP hR
  have hS : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (mulLeM_7 w he h3))
  have hS1 : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition +
      ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
      (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) + 2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 -
               IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine mulLeM_7 w ?_ (hsq _ hR)
      rw [pow_two]; exact mulLeM_7 w hP hP1
    · exact mulLeM_7 w (mulLeM_7 w hPR he1) h3
    · exact mulLeM_7 w hS (hsq _ h3)
    · refine mulLeM_7 w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine mulLeM_7 w (mulLeM_7 w ?_ h1) h2
      rw [mul_assoc]; exact mulLeM_10 w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have hbrImpl : w (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
      p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) - p ^ 2 * ((submoduleInProof_24 -
      uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 +
      (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition + ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring -
               IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
      2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans hMBound_9)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring -
          IsOpenConvexCondition) * InlIdentityReprCondition) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl hbrImpl
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans hMBound_9)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem submoduleInProof_559 {F : Type} [Field F] (u a p ρ submoduleInProof_24 uniformPointsIffValuationSubring IsOpenConvexCondition InlIdentityReprCondition : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) +
        p ^ 2 * ρ * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) -
        p ^ 2 * ((submoduleInProof_24 - uniformPointsIffValuationSubring) ^ 2 * (submoduleInProof_24 - IsOpenConvexCondition) ^ 2 + (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition +
          ((submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) + (submoduleInProof_24 + InlIdentityReprCondition - uniformPointsIffValuationSubring - IsOpenConvexCondition) * InlIdentityReprCondition) * InlIdentityReprCondition ^ 2 +
          (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * ((submoduleInProof_24 - uniformPointsIffValuationSubring) * IsOpenConvexCondition + (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring) +
          2 * (submoduleInProof_24 - uniformPointsIffValuationSubring) * (submoduleInProof_24 - IsOpenConvexCondition) * uniformPointsIffValuationSubring * IsOpenConvexCondition)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) -
          (IsOpenConvexCondition / u ^ 4)) + ((submoduleInProof_24 / u ^ 4) + (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) -
          (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) -
              (IsOpenConvexCondition / u ^ 4)) + ((submoduleInProof_24 / u ^ 4) + (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) -
              (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) ^ 2 * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) ^ 2 +
              ((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) +
              (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4) +
            (((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) + ((submoduleInProof_24 / u ^ 4) +
                (InlIdentityReprCondition / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4)) * (InlIdentityReprCondition / u ^ 4) ^ 2 +
            ((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (((submoduleInProof_24 / u ^ 4) -
                (uniformPointsIffValuationSubring / u ^ 4)) * (IsOpenConvexCondition / u ^ 4) + ((submoduleInProof_24 / u ^ 4) - (IsOpenConvexCondition / u ^ 4)) * (uniformPointsIffValuationSubring / u ^ 4)) +
            2 * ((submoduleInProof_24 / u ^ 4) - (uniformPointsIffValuationSubring / u ^ 4)) * ((submoduleInProof_24 / u ^ 4) -
                (IsOpenConvexCondition / u ^ 4)) * (uniformPointsIffValuationSubring / u ^ 4) * (IsOpenConvexCondition / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem equivPermLeMax_7 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c) (he : ¬ firstPairValuationRatio w c < 1) :
    (maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (weightedWronskianRatio D w c) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, hNeInProof, -, -⟩ := hs
  have hZImpl : firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ eighthPowerGapRatio w c < 1 ∧ pairedWronskianRatio D w c < maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c < maxWronskianRatio D w c := by
    have h := hr
    unfold ToMultisetCondition at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := hZImpl
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have hn0Impl : 0 < maxCoordinateValuation w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (hNeInProof 0))) (hle 0)
  have hnz : maxCoordinateValuation w c ≠ 0 := hn0Impl.ne'
  have hMaxEqDivLtOne : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [firstPairValuationRatio, div_lt_one₀ hn0Impl]; exact h)
  have hMaxEqDivEqOneIffEq : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := finCasesAcRflEq_2 w c 2
    have e1 : firstPairValuationRatio w (existsFrameFlat c) = max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c := by
      rw [firstPairValuationRatio, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio eighthPowerDifference at h
    rwa [div_lt_one₀ (pow_pos hn0Impl 8)] at h
  obtain ⟨h0, h1⟩ := ltTrichotomyExfalsoEq_2 w _ _ _ hMaxEqDivLtOne hbe
  have hSubEqMvPolynomial : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := ltTrichotomyExfalsoEq_2 w _ _ _ hMaxEqDivEqOneIffEq hSubEqMvPolynomial
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h8Impl := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at h8Impl
    linear_combination (1 / 8 : F) * h8Impl
  have hm0 : scaledDifferentialMinor D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [scaledDifferentialMinor, succAboveIdentity_8]; rfl
  have hm2Impl : scaledDifferentialMinor D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [scaledDifferentialMinor, succAboveIdentity_8]; rfl
  obtain ⟨ρ, hNatDegreeStrictBound_2⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * maxCoordinateValuation w c ^ 8 := by rw [hNatDegreeStrictBound_2]; exact (hR K F w δ h2 hap).1 c heq
  have hE := powIdentity_745 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (scaledDifferentialMinor D δ c 0) (scaledDifferentialMinor D δ c 2) ρ heq hd hm0 hm2Impl hNatDegreeStrictBound_2
  have c0 : c 0 ≠ 0 := hNeInProof 0
  have c2 : c 2 ≠ 0 := hNeInProof 2
  have hdiff : equivPerm_6 D δ c - equivPerm_8 D δ c = (c 2 ^ 14 * (scaledDifferentialMinor D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold equivPerm_6 equivPerm_8 eighthPowerDifference coordinateWronskian
    field_simp
  rw [hE, submoduleInProof_559 (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ c) =
      w (2 * ((c 2 ^ 7 * scaledDifferentialMinor D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : maxCoordinateValuation w c ^ 7 * maxCoordinateValuation w c ^ 14 = maxCoordinateValuation w c * maxCoordinateValuation w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (maxCoordinateValuation w c * maxCoordinateValuation w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have hPowBound_90 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (scaledDifferentialMinor D δ c 0) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    have hmn : scaledMinorValuationRatio D w δ c 0 ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 0)
    have e : w (scaledDifferentialMinor D δ c 0) = scaledMinorValuationRatio D w δ c 0 * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * scaledDifferentialMinor D δ c 0 / c 0 ^ 10) ≤ maxWronskianRatio D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos hn0Impl 10)]
    calc maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 0) ≤ maxCoordinateValuation w c ^ 7 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ maxWronskianRatio D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos hn0Impl 2)]; exact hPowBound_90
  have hLamBound_4 : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos hn0Impl 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos hn0Impl 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have hW1Impl : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have heImpl := submoduleLeMax_4 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := submoduleInProof_613 w _ _ _ _ _ _ _ (maxWronskianRatio D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' hLamBound_4
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) heImpl (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, hMaxEqDivLtOne, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, hW1Impl, mul_one]; exact hc
    have hEquivPermIdentity_2 : eighthPowerGapRatio w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold eighthPowerGapRatio eighthPowerDifference
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have hExpIdentity_7 : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold weightedWronskianRatio
      rw [hem, hEquivPermIdentity_2, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [hExpIdentity_7, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem powIdentity_679 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 1 = c 1 ^ 7 * scaledDifferentialMinor D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * coordinateWronskian D c 2 3 := by
  have subNeZero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have e11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have e12Impl : (1 : Fin 4).succAbove 2 = 3 := rfl
  have mulIdentity_22 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hPermIdentity : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hPowEqLinearCombination : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    subNeZero, e11, e12Impl, mulIdentity_22, hPermIdentity, hPowEqLinearCombination]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem equivPermEqPow_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    equivPerm_8 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDifferentialMinor D δ c 1 ^ 2 + coordinateWronskian D c 2 3 *
      (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14 := by
  have subNeZero_2 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have subNeZero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have e11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have e12Impl : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [equivPerm_8, eighthPowerDifference, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, subNeZero_2, e21, e22, subNeZero, e11, e12Impl]

theorem equivPermEqPow_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) =
      -(coordinateWronskian D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * scaledDifferentialMinor D δ c 0 + coordinateWronskian D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := powIdentity_679 D δ c heq hd
  rw [equivPermEqPow_5, equivPerm_6]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := scaledDifferentialMinor D δ c 0
  set m1 := scaledDifferentialMinor D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + coordinateWronskian D c 2 3 * (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + coordinateWronskian D c 2 3 * (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [coordinateWronskian] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem powIdentity_935 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  linear_combination h

theorem powBoundInProof_1705 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (hMulLeQ_2 : w 2 * u ≤ Q) (hAevalEqZero_3 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have hE2Impl : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG hE2Impl hrel
  have hAsIdealIff : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have aevalInProof_82 : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have squarefreeInProof_10 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have hGt_9 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) aevalInProof_82
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, hE2Impl]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans hMulLeQ_2) (not_le.mpr hlt)
  have hGLeLam : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ aevalInProof_82
    · rw [map_mul]; exact mul_le_mul' hGt_9 hd
  have hMulEqBy_194 : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left hMulLeQ_2 u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans hMulEqBy_194) hGLeLam
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * hE2Impl
  rw [hK]
  have hCardIdentity_14 : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (hGLeLam.trans (mul_le_mul_left hAevalEqZero_3 u)) _
  have hprodImpl : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel hCardIdentity_14)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hMulLeQ_2 u) u) u) _
  have aevalPderiv_5 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ hAsIdealIff) aevalInProof_82) aevalInProof_82
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ aevalInProof_82) squarefreeInProof_10) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' hGLeLam hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) aevalInProof_82) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) aevalInProof_82) (Valuation.map_add_le _ hAsIdealIff aevalInProof_82)
  refine Valuation.map_add_le _ hprodImpl ?_
  rw [map_mul]; exact mul_le_mul_right aevalPderiv_5 _

theorem powIdentity_1024 (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_448 (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_1126 (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_858 (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_787 (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_1032 (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem powIdentity_695 (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem equivPermLeMax_9 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c) (he : ¬ firstPairValuationRatio w c < 1) :
    (maxCoordinateValuation w c * w (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (weightedWronskianRatio D w c) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hd := powIdentity_935 D c heq
  have hk := equivPermEqPow_13 D δ c heq hd (hNeInProof 0) (hNeInProof 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [ToMultisetCondition, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof i)
  have hn0Impl : 0 < maxCoordinateValuation w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < maxCoordinateValuation w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k hn0Impl.ne')
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 :=
    le_antisymm ((div_le_one₀ hn0Impl).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := (div_eq_one_iff_eq hn0Impl.ne').mp hUnfoldIdentity_7
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have h := hnb
    rwa [eighthPowerGapRatio, eighthPowerDifference, div_lt_one₀ (hnk 8)] at h
  have swapApplyDef : w (c 0) = maxCoordinateValuation w c := by
    by_contra h
    have hlt : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = maxCoordinateValuation w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have h8Impl : w (c 0 ^ 8 - c 1 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h8Impl hbe.ne
  have hH1NeZero : w (c 1) = maxCoordinateValuation w c := by
    by_contra h
    have hlt : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 1) h
    have h8Impl : w (c 0 ^ 8 - c 1 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, swapApplyDef]
      rw [Valuation.map_pow, Valuation.map_pow, swapApplyDef]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h8Impl hbe.ne
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (scaledDifferentialMinor D δ c 0) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    have h : scaledMinorValuationRatio D w δ c 0 ≤ maxWronskianRatio D w c :=
      (Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [scaledMinorValuationRatio, div_le_iff₀ (hnk 3)] at h
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hc4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * maxCoordinateValuation w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have hMulLeQ_2 : w 2 * maxCoordinateValuation w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have hAevalEqZero_3 : Q ≤ maxCoordinateValuation w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (hc4Impl 0) (hc4Impl 1)) ?_
    calc w 2 * maxCoordinateValuation w c ^ 4 ≤ 1 * maxCoordinateValuation w c ^ 4 := mul_le_mul_left hEquivEqBy _
      _ = maxCoordinateValuation w c ^ 4 := one_mul _
  have hEvalIdentity_2 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := powBoundInProof_1705 w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (hc4Impl 0) (hc4Impl 1) (hc4Impl 2) (hc4Impl 3) hEquivEqBy hPQ hMulLeQ_2 hAevalEqZero_3 hEvalIdentity_2
  have hbbImpl : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [hbbImpl] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = maxWronskianRatio D w c := ⟨_, rfl⟩
  rw [← hT] at hplImpl hm0
  have hA : w (2 * c 1 ^ 7 * H * scaledDifferentialMinor D δ c 0) ≤ w 2 * T * Q * maxCoordinateValuation w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, hH1NeZero]
    calc w 2 * maxCoordinateValuation w c ^ 7 * w H * w (scaledDifferentialMinor D δ c 0) ≤
          w 2 * maxCoordinateValuation w c ^ 7 * (Q * maxCoordinateValuation w c ^ 4) * (T * maxCoordinateValuation w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * maxCoordinateValuation w c ^ 14 := powIdentity_1024 _ _ _ _
  have hB : w (coordinateWronskian D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * maxCoordinateValuation w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * maxCoordinateValuation w c ^ 2 * (w 2 * (Q * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4)) :=
          mul_le_mul' (hplImpl 2 3) hX
      _ = w 2 * T * Q * maxCoordinateValuation w c ^ 14 := powIdentity_448 _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * maxCoordinateValuation w c ^ 2 * (w 2 * T * Q * maxCoordinateValuation w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (hplImpl 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, swapApplyDef, hH1NeZero] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (equivPerm_6 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : maxCoordinateValuation w c * x * maxCoordinateValuation w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc maxCoordinateValuation w c ^ 16 * (maxCoordinateValuation w c * x * maxCoordinateValuation w c ^ 4) = maxCoordinateValuation w c ^ 7 * maxCoordinateValuation w c ^ 14 * x :=
          powIdentity_1126 _ _
      _ ≤ T * maxCoordinateValuation w c ^ 2 * (w 2 * T * Q * maxCoordinateValuation w c ^ 14) := hY
      _ = maxCoordinateValuation w c ^ 16 * (w 2 * T * T * Q) := powIdentity_858 _ _ _ _
  have hsq : (maxCoordinateValuation w c * x) ^ 2 * maxCoordinateValuation w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (maxCoordinateValuation w c * x) ^ 2 * maxCoordinateValuation w c ^ 8 = (maxCoordinateValuation w c * x * maxCoordinateValuation w c ^ 4) ^ 2 := by
          rw [mul_pow _ (maxCoordinateValuation w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * maxCoordinateValuation w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), powIdentity_787]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have h2InProof_4 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, hH1NeZero]; exact hc
    have hbeqImpl : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left h2InProof_4]
    have hPowIdentity_658 : eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [eighthPowerGapRatio, eighthPowerDifference, div_mul_cancel₀ _ (hnk 8).ne', hbeqImpl]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hPowIdentity_658
      exact mul_ne_zero hP0 hP0 hPowIdentity_658.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have hByIdentity_867 : w 4 ≤ eighthPowerGapRatio w c := by
      rw [eighthPowerGapRatio, eighthPowerDifference, le_div_iff₀ (hnk 8), h4, hbeqImpl, powIdentity_695]
      exact mul_le_mul' hc.le hc.le
    have hExpIdentity_7 : weightedWronskianRatio D w c = T ^ 4 * eighthPowerGapRatio w c := by
      rw [weightedWronskianRatio, hUnfoldIdentity_7, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left hByIdentity_867, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hNbNonneg]
    rw [powIdentity_1032 _ _ _ _ _ hPowIdentity_658, ← hExpIdentity_7]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem unfoldMatrixEq_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem valueNeZero_494 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : maxCoordinateValuation w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem subLeMax_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤
      S.finsuppStrictBound 8 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
  have hn := valueNeZero_494 S.finsuppStrictBound c hb
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.finsuppStrictBound (coordinateWronskian D c 0 1) = firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  have e3Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 3 = maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := pow_succ' (maxCoordinateValuation S.finsuppStrictBound c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.finsuppStrictBound (c i) * S.finsuppStrictBound (coordinateWronskian D c j l) ≤
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    intro i hi j l
    have hc : S.finsuppStrictBound (c i) ≤ firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.finsuppStrictBound (c i) * S.finsuppStrictBound (coordinateWronskian D c j l)
        ≤ (firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := mul_le_mul' hc (hplImpl j l)
      _ = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by rw [e3Impl]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have factorialBound : S.finsuppStrictBound (c 3) * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    calc S.finsuppStrictBound (c 3) * S.finsuppStrictBound (coordinateWronskian D c 0 1) ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = firstWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by rw [e3Impl]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := subLeMax_17 S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le factorialBound (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem equivPermLeMax_18 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c)
    (hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) ≤ S.finsuppStrictBound 8 * E * maxCoordinateValuation S.finsuppStrictBound c ^ 3)
    (hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0) = M * maxCoordinateValuation S.finsuppStrictBound c ^ 3) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * M) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_6 D (S.δ d) c - equivPerm_6 D S.δ0 c =
      (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0) / c 0 ^ 7 := by
    unfold equivPerm_6; rw [← powEqAdd_23]; ring
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) *
        ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) + 2 * scaledDifferentialMinor D S.δ0 c 0)) / maxCoordinateValuation S.finsuppStrictBound c ^ 7)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * M) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) / maxCoordinateValuation S.finsuppStrictBound c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have e7Impl : maxCoordinateValuation S.finsuppStrictBound c ^ 7 = maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), e7Impl]
        ac_rfl

theorem equivPermLeMax_17 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c)
    (hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) ≤ S.finsuppStrictBound 8 * E * maxCoordinateValuation S.finsuppStrictBound c ^ 3) :
    maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c) ≤
      S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) := by
  by_cases hn : maxCoordinateValuation S.finsuppStrictBound c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : equivPerm_8 D (S.δ d) c - equivPerm_8 D S.δ0 c = c 0 ^ 7 *
      ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold equivPerm_8; rw [← powEqAdd_23]; ring
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 2) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := addLeMax_50 S.finsuppStrictBound _ _ _ _ _ hu hm
  have h0 : S.finsuppStrictBound (c 0) ≤ maxCoordinateValuation S.finsuppStrictBound c :=
    Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < maxCoordinateValuation S.finsuppStrictBound c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound (c 0) ^ 7 * S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) *
        ((scaledDifferentialMinor D (S.δ d) c 2 - scaledDifferentialMinor D S.δ0 c 2) + 2 * scaledDifferentialMinor D S.δ0 c 2)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14)
      ≤ maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (S.finsuppStrictBound 8 * E *
          max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) *
          (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) / maxCoordinateValuation S.finsuppStrictBound c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hPowEqPowLePowRight_27 : maxCoordinateValuation S.finsuppStrictBound c ^ 14 =
            maxCoordinateValuation S.finsuppStrictBound c * (maxCoordinateValuation S.finsuppStrictBound c ^ 7 * (maxCoordinateValuation S.finsuppStrictBound c ^ 3 * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hPowEqPowLePowRight_27]
        ac_rfl

theorem maxIdentity_258 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h2 : S.finsuppStrictBound 16 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) x0) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) x0) := by
  have hb := hs.ne 0
  have hn := valueNeZero_494 S.finsuppStrictBound c hb
  obtain ⟨analyticAtInProof, l1⟩ := ltOfLtOfLeZeroLtIffLt_2 S.finsuppStrictBound c hb he
  obtain ⟨e2, e3Impl⟩ := existsMemEqSupUnivEq S.finsuppStrictBound c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact analyticAtInProof
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := subLeMax_38 S d c hb
  have t := iffKeyFinCases S d c hs.eq hb he
  set E := max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) with hE
  have hfin : S.finsuppStrictBound 8 * E * max (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) ≤ x0 := by
    have hMDivisibility : S.finsuppStrictBound 64 = S.finsuppStrictBound 8 * S.finsuppStrictBound 8 := by rw [← map_mul]; norm_num
    have expInProof_148 : S.finsuppStrictBound 16 = S.finsuppStrictBound 8 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.finsuppStrictBound 8 * E) (S.finsuppStrictBound 2 * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [expInProof_148]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [hMDivisibility, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have mvPolynomialInProof : equivPermLam 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [mvPolynomialInProof] at t0 t2 ⊢
    refine maxIdentity_127 S d c x0 t0 t2 (fun h => absurd h analyticAtInProof.ne)
      (fun _ => (equivPermLeMax_17 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have k2Impl : equivPermLam 2 c = existsFrameFlat c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [k2Impl] at t0 t2 ⊢
    have nb : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) = maxCoordinateValuation S.finsuppStrictBound c := finCasesAcRflEq_2 S.finsuppStrictBound c 2
    have h0Impl : S.finsuppStrictBound (existsFrameFlat c 0) = maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) := by rw [nb]; exact e2
    have hu' : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) (existsFrameFlat c) 0 - scaledDifferentialMinor D S.δ0 (existsFrameFlat c) 0) ≤
        S.finsuppStrictBound 8 * E * maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) ^ 3 := by
      rw [unfoldMatrixEq_12, unfoldMatrixEq_12, nb]; exact hu
    have hm' : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (existsFrameFlat c) 0) =
        scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 * maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) ^ 3 := by
      rw [unfoldMatrixEq_12, nb]; unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine maxIdentity_127 S d (existsFrameFlat c) x0 t0 t2
      (fun _ => (equivPermLeMax_18 S d (existsFrameFlat c) E _ h0Impl hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) analyticAtInProof.ne) (fun h _ => absurd h0Impl h)

theorem powIdentity_861 (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem mulLePow_145 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [powIdentity_861]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem mulStrictBound_45 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem eLtM {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem mulLtPow_7 {a E M x0 mu r B : Γ} (hmuImpl : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl hmuImpl) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem addLePow_228 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (hmuImpl : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have hMapMulIdentity_9 : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have hPowEqPowAdd_2 : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have e8 : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := addLeMax_50 v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [hPowEqPowAdd_2]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le hmuImpl
          _ = v 64 * E ^ 2 := by rw [hMapMulIdentity_9, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have e7Impl : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), e7Impl]
          ac_rfl
  · right
    push Not at hA
    have hO' := hO hA
    have hq0Impl : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at hO'
      exact absurd hO' (not_lt_of_ge zero_le)
    have hMulEqBy_166 : v 4 * E < M := by
      have hmu1 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le hmuImpl
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le hmu1
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [e8, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right hMulEqBy_166 hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have hMulLtN : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have hPowEqMapMul : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact hO'
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left hPowEqMapMul, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr hq0Impl)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hMulLtN) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem maxIdentity_137 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (dualNumberDir toOverBaseChange : F)
    (h : maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (dualNumberDir - toOverBaseChange) ≤ x0 ∨ S.finsuppStrictBound (dualNumberDir - toOverBaseChange) < S.finsuppStrictBound toOverBaseChange) :
    logLeNatAbs (max (maxCoordinateValuation (S.w d) c * S.w d dualNumberDir) x0) = logLeNatAbs (max (maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound toOverBaseChange) x0) := by
  rcases h with h | h
  · exact maxIdentity_256 S d c x0 _ _ h
  · rw [maxIdentity_194 ((detFinThree (mapEqZeroSize S d) c).mul (mapEqZeroSize S d dualNumberDir)),
      Valuation.map_eq_of_sub_lt S.finsuppStrictBound h]

theorem analyticAtFinCasesLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio w c < 1) :
    w (c 0) < maxCoordinateValuation w c ∧ w (c 1) < maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
  obtain ⟨analyticAtInProof, l1⟩ := ltOfLtOfLeZeroLtIffLt_2 w c (hs.ne 0) he
  obtain ⟨e2, e3Impl⟩ := existsMemEqSupUnivEq w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact analyticAtInProof
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨analyticAtInProof, l1, e2, e3Impl⟩

theorem mulLePow_141 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : maxCoordinateValuation w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * maxCoordinateValuation w c) ∧ w (c 0) ≤ firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 1) ≤ firstPairValuationRatio w c * maxCoordinateValuation w c ∧
    (∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
    w (coordinateWronskian D c 1 0) ≤ firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem equivPermBound_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ)
    (h2 : S.finsuppStrictBound 2 < 1)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h4 : S.finsuppStrictBound 256 * firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c *
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 3 ≤ x0 ^ 2) :
    maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 c) * S.finsuppStrictBound (equivPerm_8 D (S.δ d) (equivPermLam 1 c) - equivPerm_8 D S.δ0 (equivPermLam 1 c)) ≤ x0 ∨
      S.finsuppStrictBound (equivPerm_8 D (S.δ d) (equivPermLam 1 c) - equivPerm_8 D S.δ0 (equivPermLam 1 c)) <
        S.finsuppStrictBound (equivPerm_8 D S.δ0 (equivPermLam 1 c)) := by
  obtain ⟨analyticAtInProof, -, -, e3Impl⟩ := analyticAtFinCasesLt S.finsuppStrictBound c hs he
  have hn : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le analyticAtInProof)
  obtain ⟨toAffinePoint, b0Impl, b1Impl, bp, hDetFinThree_45⟩ := mulLePow_141 D S.finsuppStrictBound c hn
  rw [finCasesAcRflEq_2]
  obtain ⟨b, hb⟩ : ∃ b, b = equivPermLam 1 c := ⟨_, rfl⟩
  rw [← hb]
  have mvPolynomialInProof : b 0 = c 1 := by rw [hb]; rfl
  have k1Impl : b 1 = c 0 := by rw [hb]; rfl
  have k2Impl : b 2 = c 3 := by rw [hb]; rfl
  have k3 : b 3 = c 2 := by rw [hb]; rfl
  have invPosCastPosLt : coordinateWronskian D b 0 1 = coordinateWronskian D c 1 0 := by rw [hb]; rfl
  have addIdentity_62 : coordinateWronskian D b 0 3 = coordinateWronskian D c 1 2 := by rw [hb]; rfl
  have hNonnegativeEqKey : coordinateWronskian D b 1 3 = coordinateWronskian D c 0 2 := by rw [hb]; rfl
  set n := maxCoordinateValuation S.finsuppStrictBound c with hnd
  set E := max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) with hE
  have T1 : S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ E * n ^ 3 :=
    mulLePow_145 (toAffinePoint 2) hDetFinThree_45 (by rw [one_mul]; exact le_max_left _ _)
  have T2Impl : S.finsuppStrictBound (c 0) * S.finsuppStrictBound (coordinateWronskian D c 1 2) ≤ E * n ^ 3 :=
    mulLePow_145 b0Impl (bp 1 2) (le_max_right _ _)
  have SpanBoundArithmeticActionCondition : S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 0 2) ≤ E * n ^ 3 :=
    mulLePow_145 b1Impl (bp 0 2) (le_max_right _ _)
  have hdm := subLeMax_17 S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, k3, invPosCastPosLt, k1Impl, addIdentity_62, mvPolynomialInProof, hNonnegativeEqKey] at hdm
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b 2 - scaledDifferentialMinor D S.δ0 b 2) ≤ S.finsuppStrictBound 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 T2Impl) SpanBoundArithmeticActionCondition))
  have hEquivPermEqPow_2 : equivPerm_8 D (S.δ d) b - equivPerm_8 D S.δ0 b = b 0 ^ 7 *
      ((scaledDifferentialMinor D (S.δ d) b 2 - scaledDifferentialMinor D S.δ0 b 2) *
        ((scaledDifferentialMinor D (S.δ d) b 2 - scaledDifferentialMinor D S.δ0 b 2) + 2 * scaledDifferentialMinor D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold equivPerm_8; ring
  have detEqZero : equivPerm_8 D S.δ0 b = (b 0 ^ 7 * scaledDifferentialMinor D S.δ0 b 2 ^ 2 +
      coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)) / b 2 ^ 14 := rfl
  rw [hEquivPermEqPow_2, detEqZero]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c ≤ 1 := he.le
  have hPowIdentity_933 : (S.finsuppStrictBound (c 1) / n) ^ 7 ≤ firstPairValuationRatio S.finsuppStrictBound c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr b1Impl) 7
  have hq : S.finsuppStrictBound (b 0 ^ 7) = (S.finsuppStrictBound (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, mvPolynomialInProof, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.finsuppStrictBound (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, k2Impl, e3Impl]
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine addLePow_228 S.finsuppStrictBound h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (hPowIdentity_933.trans (pow_le_one₀ zero_le hUnfoldIdentity_7)) hu hm h1 fun hx => ?_
  have hMulEqMapMul_11 : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 = S.finsuppStrictBound 256 := by rw [← map_mul]; norm_num
  have h4Impl : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 * firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c * E ^ 3 ≤ x0 ^ 2 := by
    rw [hMulEqMapMul_11]; exact h4
  have hlt := mulLtPow_7 hPowIdentity_933 h4Impl hx
  have hbe : S.finsuppStrictBound (eighthPowerDifference b) ≤ n ^ 8 := by
    unfold eighthPowerDifference
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, mvPolynomialInProof]; exact pow_le_pow_left₀ zero_le ((toAffinePoint _).trans (one_mul n).le) 8
    · rw [map_pow, k1Impl]; exact pow_le_pow_left₀ zero_le ((toAffinePoint _).trans (one_mul n).le) 8
  have hsum : S.finsuppStrictBound (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, k2Impl, e3Impl, k3, invPosCastPosLt, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, mvPolynomialInProof, hNonnegativeEqKey, mul_assoc]
      exact mul_le_mul' hbe SpanBoundArithmeticActionCondition
  have hP : S.finsuppStrictBound (coordinateWronskian D b 1 3 * (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)) ≤
      maxWronskianRatio D S.finsuppStrictBound c * E * n ^ 13 := by
    rw [map_mul]
    calc S.finsuppStrictBound (coordinateWronskian D b 1 3) * S.finsuppStrictBound (b 2 ^ 8 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * coordinateWronskian D b 1 3)
        ≤ maxWronskianRatio D S.finsuppStrictBound c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [hNonnegativeEqKey]; exact bp 0 2) hsum
      _ = maxWronskianRatio D S.finsuppStrictBound c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.finsuppStrictBound (b 0 ^ 7) * S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) ^ 2 =
      (S.finsuppStrictBound (c 1) / n) ^ 7 * (S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem equivPermBound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ) (h2 : S.finsuppStrictBound 2 < 1)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h3 : S.finsuppStrictBound 256 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 ≤ x0 ^ 2) :
    maxCoordinateValuation S.finsuppStrictBound (equivPermLam 3 c) * S.finsuppStrictBound (equivPerm_6 D (S.δ d) (equivPermLam 3 c) - equivPerm_6 D S.δ0 (equivPermLam 3 c)) ≤ x0 ∨
      S.finsuppStrictBound (equivPerm_6 D (S.δ d) (equivPermLam 3 c) - equivPerm_6 D S.δ0 (equivPermLam 3 c)) <
        S.finsuppStrictBound (equivPerm_6 D S.δ0 (equivPermLam 3 c)) := by
  obtain ⟨analyticAtInProof, -, -, e3Impl⟩ := analyticAtFinCasesLt S.finsuppStrictBound c hs he
  have hn : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le analyticAtInProof)
  obtain ⟨toAffinePoint, b0Impl, b1Impl, bp, hDetFinThree_45⟩ := mulLePow_141 D S.finsuppStrictBound c hn
  rw [finCasesAcRflEq_2]
  obtain ⟨b, hb⟩ : ∃ b, b = equivPermLam 3 c := ⟨_, rfl⟩
  rw [← hb]
  have mvPolynomialInProof : b 0 = c 3 := by rw [hb]; rfl
  have k1Impl : b 1 = c 2 := by rw [hb]; rfl
  have k2Impl : b 2 = c 1 := by rw [hb]; rfl
  have k3 : b 3 = c 0 := by rw [hb]; rfl
  have nonnegativeIdentity_3 : coordinateWronskian D b 1 2 = coordinateWronskian D c 2 1 := by rw [hb]; rfl
  have hNonnegativeEqKey : coordinateWronskian D b 1 3 = coordinateWronskian D c 2 0 := by rw [hb]; rfl
  have hNonnegativeEqLeMaxRight : coordinateWronskian D b 2 3 = coordinateWronskian D c 1 0 := by rw [hb]; rfl
  set n := maxCoordinateValuation S.finsuppStrictBound c with hnd
  set E := max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) with hE
  have T1 : S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ E * n ^ 3 :=
    mulLePow_145 (toAffinePoint 2) hDetFinThree_45 (by rw [one_mul]; exact le_max_left _ _)
  have T2Impl : S.finsuppStrictBound (c 0) * S.finsuppStrictBound (coordinateWronskian D c 2 1) ≤ E * n ^ 3 :=
    mulLePow_145 b0Impl (bp 2 1) (le_max_right _ _)
  have SpanBoundArithmeticActionCondition : S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0) ≤ E * n ^ 3 :=
    mulLePow_145 b1Impl (bp 2 0) (le_max_right _ _)
  have hdm := subLeMax_17 S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, k3, nonnegativeIdentity_3, k2Impl, hNonnegativeEqKey, k1Impl, hNonnegativeEqLeMaxRight] at hdm
  have hu : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b 0 - scaledDifferentialMinor D S.δ0 b 0) ≤ S.finsuppStrictBound 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T2Impl SpanBoundArithmeticActionCondition) T1))
  have hEquivPermEqPow_2 : equivPerm_6 D (S.δ d) b - equivPerm_6 D S.δ0 b = 1 *
      ((scaledDifferentialMinor D (S.δ d) b 0 - scaledDifferentialMinor D S.δ0 b 0) *
        ((scaledDifferentialMinor D (S.δ d) b 0 - scaledDifferentialMinor D S.δ0 b 0) + 2 * scaledDifferentialMinor D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold equivPerm_6; ring
  have detEqZero : equivPerm_6 D S.δ0 b = (1 * scaledDifferentialMinor D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) / b 0 ^ 7 := by
    unfold equivPerm_6; ring
  rw [hEquivPermEqPow_2, detEqZero]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.finsuppStrictBound (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.finsuppStrictBound (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, mvPolynomialInProof, e3Impl]
  have hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine addLePow_228 S.finsuppStrictBound h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have hMulEqMapMul_11 : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 = S.finsuppStrictBound 256 := by rw [← map_mul]; norm_num
  have h3Impl : S.finsuppStrictBound 16 * S.finsuppStrictBound 16 * E ^ 4 ≤ x0 ^ 2 := by rw [hMulEqMapMul_11]; exact h3
  have coreInProof_94 := eLtM h3Impl (by rwa [one_mul] at hx)
  have hAddBound_21 : E * n ^ 3 < S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right coreInProof_94 hn3
  rw [← hm] at hAddBound_21
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, k1Impl, k2Impl, hNonnegativeEqKey, hNonnegativeEqLeMaxRight]
  calc S.finsuppStrictBound (c 2) * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0) * S.finsuppStrictBound (coordinateWronskian D c 1 0)
      = (S.finsuppStrictBound (c 2) * S.finsuppStrictBound (coordinateWronskian D c 1 0)) * (S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 SpanBoundArithmeticActionCondition
    _ < S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) * S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 b 0) := mulStrictBound_45 hAddBound_21

theorem maxIdentity_278 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio S.finsuppStrictBound c < 1) (x0 : Γ)
    (h1 : S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ x0)
    (h3 : S.finsuppStrictBound 256 * max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.finsuppStrictBound 256 * firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c *
      max (firstWronskianRatio D S.finsuppStrictBound c) (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) x0) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) x0) := by
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, e3Impl⟩ := analyticAtFinCasesLt S.finsuppStrictBound c hs he
  rcases hk with rfl | rfl
  · have t0 := iffKeyFinCases S d c hs.eq (hs.ne 0) he 1 0
    have t2 := iffKeyFinCases S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.finsuppStrictBound (equivPermLam 1 c 0) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 c) := by
      rw [finCasesAcRflEq_2]; exact l1.ne
    have y2 : S.finsuppStrictBound (equivPermLam 1 c 2) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 c) := by
      rw [finCasesAcRflEq_2]; exact e3Impl
    unfold derivativeInProof_2
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact maxIdentity_137 S d _ x0 _ _ (equivPermBound_3 S d c hs he x0 h2 h1 h4)
  · have t0 := iffKeyFinCases S d c hs.eq (hs.ne 0) he 3 0
    have y0Impl : S.finsuppStrictBound (equivPermLam 3 c 0) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam 3 c) := by
      rw [finCasesAcRflEq_2]; exact e3Impl
    unfold derivativeInProof_2
    rw [if_pos y0Impl, if_pos (t0.mpr y0Impl)]
    exact maxIdentity_137 S d _ x0 _ _ (equivPermBound S d c hs he x0 h2 h1 h3)

theorem ltTrichotomyMaxEqRightEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h8Impl, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem xLeY_23 (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem unfoldValuationEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [show coordinateWronskian D a j i = -coordinateWronskian D a i j by unfold coordinateWronskian; ring, Valuation.map_neg]

theorem powBoundOneBound_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (k : Fin 4) : SubMatrixRelEqCases D (equivPermLam k c) := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat, hNeInProof]
  · fin_cases k
    · exact ⟨oneMemPow, powBoundInProof, oneBound⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow h.symm, fun h => powBoundInProof (by linear_combination heq + h),
        fun h => oneBound (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq + h), fun h => powBoundInProof h.symm,
        fun h => oneBound (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq - h),
        fun h => powBoundInProof (by linear_combination heq - h),
        fun h => oneBound (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [equivPermLam, existsFrameFlat] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem equivPermIdentity_23 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (eighthPowerDifference (equivPermLam k c)) = w (eighthPowerDifference c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem nonnegativeIdentity_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : pairedWronskianRatio D w (equivPermLam k c) = pairedWronskianRatio D w c := by
  unfold pairedWronskianRatio
  rw [finCasesAcRflEq_2]
  congr 1
  fin_cases k
  · rfl
  · show max (w (coordinateWronskian D c 1 0)) (w (coordinateWronskian D c 3 2)) = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3))
    rw [unfoldValuationEq_5 D w c 0 1, unfoldValuationEq_5 D w c 2 3]
  · show max (w (coordinateWronskian D c 2 3)) (w (coordinateWronskian D c 0 1)) = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3))
    exact max_comm _ _
  · show max (w (coordinateWronskian D c 3 2)) (w (coordinateWronskian D c 1 0)) = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3))
    rw [unfoldValuationEq_5 D w c 2 3, unfoldValuationEq_5 D w c 0 1, max_comm]

theorem maxIdentity_80 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D S.finsuppStrictBound S.δ0 c) (he : ¬ firstPairValuationRatio S.finsuppStrictBound c < 1)
    (hnd : ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 c) (X : Γ) (hX : maxNonnegative_3 D S.finsuppStrictBound S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) := by
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.finsuppStrictBound (c i) ≤ maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ i)
  have hnpos : 0 < maxCoordinateValuation S.finsuppStrictBound c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold ToMultisetCondition at hr'
  rw [if_neg he] at hr'
  obtain ⟨valuationCondition_95, hnb, hnn, hjm⟩ := hr'
  have hMaxEqDivLtOne : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold firstPairValuationRatio; rw [div_lt_one₀ hnpos]; exact hlt
  have hPowEqZeroLtIff : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) = maxCoordinateValuation S.finsuppStrictBound c := finCasesAcRflEq_2 S.finsuppStrictBound c 2
  have hMaxEqDivEqOneIffEq : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio at valuationCondition_95
    rw [hPowEqZeroLtIff] at valuationCondition_95
    exact (div_eq_one_iff_eq hn).mp valuationCondition_95
  have hSpanGtDerivation : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    unfold eighthPowerGapRatio at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := ltTrichotomyMaxEqRightEq S.finsuppStrictBound _ _ _ hMaxEqDivLtOne hSpanGtDerivation
  have hPowEqBy_505 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, e3Impl⟩ := ltTrichotomyMaxEqRightEq S.finsuppStrictBound _ _ _ hMaxEqDivEqOneIffEq hPowEqBy_505
  have hallImpl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3Impl
  have hem : firstPairValuationRatio S.finsuppStrictBound c = 1 := by unfold firstPairValuationRatio; rw [hMaxEqDivLtOne, div_self hn]
  have algebraMapInProof_156 : (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) ^ 2 < X ^ 2 := by
    unfold DisjointSubgroupEquivCondition at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have hEqInProof_61 : S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2 ≤ X := xLeY_23 _ _ algebraMapInProof_156.le
  have hExpIdentity_7 : weightedWronskianRatio D S.finsuppStrictBound c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold maxNonnegative_3
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hByIdentity_183 : S.finsuppStrictBound 8 ≤ S.finsuppStrictBound 2 := by
    have e : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * S.finsuppStrictBound 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨hDetFinThree_7, detFinThree_15, hByIdentity_333⟩ := (equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c).1 k
  have hNbNonneg : maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) ≠ 0 := by rw [hDetFinThree_7]; exact hn
  have hDetFinThree_19 : ∀ i, S.finsuppStrictBound (equivPermLam k c i) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) := by
    intro i
    rw [hDetFinThree_7]
    fin_cases k <;> fin_cases i <;> exact hallImpl _
  have emb : firstPairValuationRatio S.finsuppStrictBound (equivPermLam k c) = 1 := by
    unfold firstPairValuationRatio; rw [hDetFinThree_19 0, hDetFinThree_19 1, max_self, div_self hNbNonneg]
  have getDInProof_2 : ¬ firstPairValuationRatio S.finsuppStrictBound (equivPermLam k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have hDetFinThree_30 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (equivPermLam k c)) = 1 := by
    have hA : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat (equivPermLam k c)) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) :=
      finCasesAcRflEq_2 S.finsuppStrictBound (equivPermLam k c) 2
    have hM : max (S.finsuppStrictBound (existsFrameFlat (equivPermLam k c) 0)) (S.finsuppStrictBound (existsFrameFlat (equivPermLam k c) 1)) =
        maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) := by
      show max (S.finsuppStrictBound (equivPermLam k c 2)) (S.finsuppStrictBound (equivPermLam k c 3)) = _
      rw [hDetFinThree_19 2, hDetFinThree_19 3, max_self]
    unfold firstPairValuationRatio
    rw [hA, hM, div_self hNbNonneg]
  have hDetFinThree_2 : eighthPowerGapRatio S.finsuppStrictBound (equivPermLam k c) = eighthPowerGapRatio S.finsuppStrictBound c := by
    unfold eighthPowerGapRatio; rw [equivPermIdentity_23 S.finsuppStrictBound c heq k, hDetFinThree_7]
  have depGt_2 : ToMultisetCondition D S.finsuppStrictBound S.δ0 (equivPermLam k c) := by
    unfold ToMultisetCondition
    rw [if_neg getDInProof_2]
    refine ⟨hDetFinThree_30, hDetFinThree_2 ▸ hnb, ?_, ?_⟩
    · rw [nonnegativeIdentity_15, detFinThree_15]; exact hnn
    · rw [hByIdentity_333, detFinThree_15]; exact hjm
  have posb : weightedWronskianRatio D S.finsuppStrictBound (equivPermLam k c) = weightedWronskianRatio D S.finsuppStrictBound c := by
    unfold weightedWronskianRatio; rw [detFinThree_15, hDetFinThree_2, emb, hem]
  have hsbImpl := powBoundOneBound_9 c hs k
  have sizesInProof_6 : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound (equivPermLam k c) *
      max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound (equivPermLam k c)) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 (equivPermLam k c)) ≤
      S.finsuppStrictBound 2 * X := by
    rw [detFinThree_15, hByIdentity_333]
    calc S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c)
        ≤ S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' hByIdentity_183 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.finsuppStrictBound 8 * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.finsuppStrictBound 2 * X := mul_le_mul' hByIdentity_183 hEqInProof_61
  obtain ⟨isAdicCompleteIdeal_2, cBImpl, cB'⟩ := equivPermBound_4 S d (equivPermLam k c) (S.finsuppStrictBound 2 * X) sizesInProof_6
  have hMaxBound_6 : max (weightedWronskianRatio D S.finsuppStrictBound (equivPermLam k c)) ((S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound (equivPermLam k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, detFinThree_15]; exact max_le hExpIdentity_7 algebraMapInProof_156.le
  have tFImpl : maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) *
      S.finsuppStrictBound (equivPerm_6 D S.δ0 (equivPermLam k c) - equivPerm_8 D S.δ0 (equivPermLam k c)) ≤ S.finsuppStrictBound 2 * X := by
    refine xLeY_23 _ _ ((equivPermLeMax_7 hR D S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity _ hsbImpl depGt_2 getDInProof_2).trans ?_)
    rw [mul_pow (S.finsuppStrictBound 2) X]; exact mul_le_mul' le_rfl hMaxBound_6
  have analyticAtId : maxCoordinateValuation S.finsuppStrictBound (equivPermLam k c) * S.finsuppStrictBound (equivPerm_6 D S.δ0 (equivPermLam k c) -
      equivPerm_8 D S.δ0 ![equivPermLam k c 0, equivPermLam k c 2, equivPermLam k c 1, equivPermLam k c 3]) ≤ S.finsuppStrictBound 2 * X := by
    refine xLeY_23 _ _ ((equivPermLeMax_9 hR D S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity _ hsbImpl depGt_2 getDInProof_2).trans ?_)
    rw [mul_pow (S.finsuppStrictBound 2) X]; exact mul_le_mul' le_rfl hMaxBound_6
  exact maxIdentity_246 S d (equivPermLam k c) hsbImpl.eq (S.finsuppStrictBound 2 * X) (fun h => Or.inl (isAdicCompleteIdeal_2 h))
    (fun h => Or.inl (cBImpl h)) (fun h _ => Or.inl (cB' h)) (fun _ _ => tFImpl) (fun _ _ _ => analyticAtId)
    (fun h => absurd (hDetFinThree_19 0) h.ne)

theorem powLeX_3 {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem powNeZero_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : SubMatrixRelEqCases D c) (k : Fin 4) :
    (equivPermLam k c 0 ^ 8 + equivPermLam k c 3 ^ 8 = equivPermLam k c 1 ^ 8 + equivPermLam k c 2 ^ 8) ∧
      ∀ j, equivPermLam k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [equivPermLam, existsFrameFlat, n]

theorem maxIdentity_275 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : SubMatrixRelEqCases D c) (X : Γ) (hX : max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) := by
  obtain ⟨heq, hNeInProof⟩ := powNeZero_34 hs k
  set c' := equivPermLam k c with hc'
  have hM := powLeX_3 hX
  obtain ⟨hnA, hep, hjm⟩ := (equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c).1 k
  obtain ⟨-, hSep_11, sep, hSep_9, hSep_10⟩ := equivPermIdentity_19 D S.finsuppStrictBound S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.finsuppStrictBound 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have hByIdentity_183 : S.finsuppStrictBound 8 ≤ S.finsuppStrictBound 2 := by
    have e8 : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [e8, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (maxWronskianRatio D S.finsuppStrictBound c) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) with hMdefImpl
  have hbound : ∀ y : Γ, y ≤ S.finsuppStrictBound 2 * max (maxWronskianRatio D S.finsuppStrictBound c') (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c') ^ 2 →
      y ≤ S.finsuppStrictBound 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c' * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c') (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c') ≤
      S.finsuppStrictBound 2 * X := by
    rw [hep, hjm]
    have a1 : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c ≤ M :=
      (mul_le_of_le_one_left' (hByIdentity_183.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c) ≤ S.finsuppStrictBound 2 * M :=
      max_le ((mul_le_mul_left hByIdentity_183 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c * max (S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound c) (S.finsuppStrictBound 2 * maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c)
        ≤ M * (S.finsuppStrictBound 2 * M) := mul_le_mul' a1 a2
      _ = S.finsuppStrictBound 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.finsuppStrictBound 2 * X := mul_le_mul_right hM _
  obtain ⟨isAdicCompleteIdeal_2, cBImpl, cB'⟩ := equivPermBound_4 S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine maxIdentity_246 S d c' heq _ (fun h => Or.inl (isAdicCompleteIdeal_2 h)) (fun h => Or.inl (cBImpl h))
    (fun h _ => Or.inl (cB' h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (equivPermLeMax_12 hR D S.finsuppStrictBound S.δ0 hsmImpl S.subgroupEquivIdentity c' heq hNeInProof h0 h2)
  · intro h0 h1 _
    have := equivPermLeMax_12 hR D S.finsuppStrictBound S.δ0 hsmImpl S.subgroupEquivIdentity ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [hNeInProof])
      (by simpa [hSep_11] using h0) (by simpa [hSep_11] using h1)
    rw [hSep_11, sep, hSep_9, hSep_10] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (equivPermLeMax_5 hR D S.finsuppStrictBound S.δ0 hsmImpl S.subgroupEquivIdentity c' heq hNeInProof h0 h1 h2)

theorem xEqOne_10 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem xLeY_28 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem xLtY_13 {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem derivationLeibnizEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (σ i) (σ j)) := by
    intro i j
    have e : coordinateWronskian D b i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hvImpl : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : maxCoordinateValuation w b = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hvImpl i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (hvImpl j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (hplImpl q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := hplImpl i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold maxWronskianRatio
  rw [hn, hs]

theorem mapOneMapOneEqZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have primrecGtUnpair : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact derivationLeibnizEq_3 D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact derivationLeibnizEq_3 D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact derivationLeibnizEq_3 D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact derivationLeibnizEq_3 D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact derivationLeibnizEq_3 D w a _ _ ![0, 3, 2, 1] (by decide) primrecGtUnpair d2
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
  · exact derivationLeibnizEq_3 D w a _ _ ![2, 1, 0, 3] (by decide) primrecGtUnpair d2
      (by intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])

theorem powBoundInProof_1356 (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have matrixInProof_26 : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have continuousLinearMapInProof : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (matrixInProof_26 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, continuousLinearMapInProof, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (matrixInProof_26 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (matrixInProof_26 2) h2)
      _ = t * X := by rw [one_mul]
  · have e7Impl : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl e7Impl) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := continuousLinearMapInProof

theorem maxBound_87 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hX : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hq : (ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) ∨
      ¬ ∃ q', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) :
    S.finsuppStrictBound 64 * max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2 ≤
      S.finsuppStrictBound 2 * X ∧
    S.finsuppStrictBound 16 * max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) *
        scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) 2 ≤ S.finsuppStrictBound 2 * X ∧
    S.finsuppStrictBound 256 * max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 4 ≤
      (S.finsuppStrictBound 2 * X) ^ 2 ∧
    S.finsuppStrictBound 256 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 7 * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) *
        max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))
          (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 3 ≤
      (S.finsuppStrictBound 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.finsuppStrictBound (algebraMap K F z) = 1 :=
    xEqOne_10 (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := mapOneMapOneEqZeroEq D S.finsuppStrictBound a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.finsuppStrictBound 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have hMDivisibility : S.finsuppStrictBound 64 = S.finsuppStrictBound 2 ^ 6 := by rw [← map_pow]; norm_num
  have expInProof_148 : S.finsuppStrictBound 16 = S.finsuppStrictBound 2 ^ 4 := by rw [← map_pow]; norm_num
  have hEqInProof_54 : S.finsuppStrictBound 256 = S.finsuppStrictBound 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := subMemSubmodule a (algebraMap K F z) q with hBEqMatrix
  have hpe : firstWronskianRatio D S.finsuppStrictBound b ≤ maxWronskianRatio D S.finsuppStrictBound b := by
    unfold firstWronskianRatio maxWronskianRatio
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.finsuppStrictBound 2 * max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ X ∧
      S.finsuppStrictBound 2 * (max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) * scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold ToMultisetCondition at hr
      rw [if_pos he] at hr
      have hE : max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) = firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b :=
        max_eq_right hr.1.le
      unfold DisjointSubgroupEquivCondition at hnd
      have hlt : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 < X :=
        xLtY_13 ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have hNeInProof : ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold xi2 at hX
      rw [dif_neg hno, dif_pos hNeInProof] at hX
      have hc : hNeInProof.choose = q := qIdentity_28 S.finsuppStrictBound a _ hζ hs _ _ hNeInProof.choose_spec he
      rw [hc] at hX
      change max (firstWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := xLeY_28 hX
      rw [← hep] at hM
      have hnr : ¬ ToMultisetCondition D S.finsuppStrictBound S.δ0 b := fun h => hno ⟨q, h⟩
      unfold ToMultisetCondition at hnr
      rw [if_pos he] at hnr
      have hsq : max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ X := by
        rcases le_or_gt (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) (firstWronskianRatio D S.finsuppStrictBound b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (firstWronskianRatio D S.finsuppStrictBound b) (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b)) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [hMDivisibility, expInProof_148, hEqInProof_54]
  exact powBoundInProof_1356 _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end MaxMaxMaxCommPosbTheory


theorem maxIdentity_188 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) ∧
        (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q') →
      ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ hs
  have hx0 : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero ((S.finsuppStrictBound.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, logLeNatAbs (max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (S.finsuppStrictBound 2 * X))) →
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) c) (S.finsuppStrictBound 2 * X)) =
        logLeNatAbs (max (univSup_4 D S.finsuppStrictBound S.δ0 c) (S.finsuppStrictBound 2 * X)) :=
    fun c h => maxIdentity_220 D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have hAlgebraMapStrictBound_5 : ∀ q' : Fin 3 × Bool, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 →
      ((ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q') ∧
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q') ∧
        ¬ DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q'')) →
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q')) (S.finsuppStrictBound 2 * X)) =
        logLeNatAbs (max (univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q')) (S.finsuppStrictBound 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := MaxMaxMaxCommPosbTheory.maxBound_87 S a z X hz hs hB.2.2.1 q' he hc
    have hscImpl := (hC0Impl q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact MaxMaxMaxCommPosbTheory.maxIdentity_258 S d _ hscImpl he _ l1 l2Impl k hk
    · exact MaxMaxMaxCommPosbTheory.maxIdentity_278 S d _ hscImpl he _ l1 expLeNorm logLeMul k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨hq0Impl, hValuationEqNotLt⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), univSup_4 D w δ (subMemSubmodule a (algebraMap K F z) (i, t)) =
        univSup_4 D w δ (subMemSubmodule a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [univSupIdentity_11 D w δ a _ i t, univSupIdentity_11 D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((hC0Impl (i, s)).2 hr).1
    have hToListEqSublist := hnd (i, s) hr
    by_cases he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1
    · exact hAlgebraMapStrictBound_5 (i, s) he (Or.inl ⟨hr, hxz, hToListEqSublist⟩)
    · have hz2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => MaxMaxMaxCommPosbTheory.maxIdentity_80 hR S d _ (hC0Impl (i, s)).1 hr he hToListEqSublist X hz2 k
  · exact hAlgebraMapStrictBound_5 (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hq0Impl
    rw [aIdentity_140]
    have hx : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
      unfold xi2
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => hValuationEqNotLt q' h)]
    have hMulLeMulLeftIdentity : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => MaxMaxMaxCommPosbTheory.maxIdentity_275 hR S d a hs X hMulLeMulLeftIdentity k

theorem univIdentity_91 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def equivPerm_48 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem equivPermIdentity_32 {F : Type} (b : Fin 4 → F) :
    existsFrameFlat b = fun i => b (equivPerm_48 i) := by
  funext i; fin_cases i <;> rfl

theorem bIdentity_40 {F : Type} (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext i; fin_cases i <;> rfl

theorem univIdentityEquivPermEq_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  rw [equivPermIdentity_32]
  exact univIdentity_91 equivPerm_48 (fun i => w (b i))

theorem unfoldUnivIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [univIdentityEquivPermEq_2, equivPermIdentity_32]
  congr 1
  exact univIdentity_91 (Equiv.prodCongr equivPerm_48 equivPerm_48)
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))

theorem detFinThreeEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    maxWronskianRatio D w (resultantIffRoots s b) = maxWronskianRatio D w b := by
  cases s
  · simp [resultantIffRoots]
  · simpa [resultantIffRoots] using unfoldUnivIdentityEq_2 D w b

theorem detFinThreeEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    maxWronskianRatio D w (subMemSubmodule a ζ (i, t)) = maxWronskianRatio D w (subMemSubmodule a ζ (i, t')) :=
  (detFinThreeEq_4 D w (evalEqZero_3 ζ i a) t).trans (detFinThreeEq_4 D w (evalEqZero_3 ζ i a) t').symm

theorem simpAllBIdentityEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : subMemSubmodule a ζ (i, t') = existsFrameFlat (subMemSubmodule a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [subMemSubmodule, resultantIffRoots, bIdentity_40]

theorem oneBound_324 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    firstPairValuationRatio w b ≤ 1 := by
  unfold firstPairValuationRatio
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem valueNeZero_605 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : maxCoordinateValuation w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem valueNeZero_678 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : firstPairValuationRatio w b ≠ 0 := by
  unfold firstPairValuationRatio
  refine div_ne_zero ?_ (valueNeZero_605 w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem valueNeZero_425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) :
    maxWronskianRatio D w b ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero 2 (valueNeZero_605 w b h))
  have h1 : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (coordinateWronskian D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem iffOfFalse {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) : AtTopCondition x y :=
  ⟨iff_of_false hx hy, h⟩

theorem oneIdentity_275 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (i : Fin 3) (t t' : Bool) (httImpl : t ≠ t') (h : ToMultisetCondition D w δ (subMemSubmodule a ζ (i, t)))
    (h' : ToMultisetCondition D w δ (subMemSubmodule a ζ (i, t'))) : firstPairValuationRatio w (subMemSubmodule a ζ (i, t)) = 1 := by
  have fl : subMemSubmodule a ζ (i, t') = existsFrameFlat (subMemSubmodule a ζ (i, t)) := simpAllBIdentityEq a ζ i t t' httImpl
  by_cases hl : firstPairValuationRatio w (subMemSubmodule a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : firstPairValuationRatio w (subMemSubmodule a ζ (i, t')) < 1
    · exact httImpl (congrArg Prod.snd (qIdentity_28 w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [ToMultisetCondition, if_neg hl', fl, bIdentity_40] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [ToMultisetCondition, if_neg hl, ← fl] at h
    rw [ToMultisetCondition, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, bIdentity_40] at h'
    exact h'.1

theorem iffMaxNonnegative (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (i : Fin 3) (t : Bool) (h : ToMultisetCondition D w δ (subMemSubmodule a ζ (i, t))) :
    (∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) ∧ DisjointSubgroupEquivCondition D w δ (subMemSubmodule a ζ q)) ↔ DisjointSubgroupEquivCondition D w δ (subMemSubmodule a ζ (i, t)) := by
  have hCwImpl := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((hCwImpl (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : maxNonnegative_3 D w δ (subMemSubmodule a ζ (i, t')) = maxNonnegative_3 D w δ (subMemSubmodule a ζ (i, t)) :=
      ((hCwImpl (i, t')).2 hr).1.symm.trans ((hCwImpl (i, t)).2 h).1
    have hep : maxWronskianRatio D w (subMemSubmodule a ζ (i, t')) = maxWronskianRatio D w (subMemSubmodule a ζ (i, t)) := detFinThreeEq_2 D w a ζ i t' t
    have hem : firstPairValuationRatio w (subMemSubmodule a ζ (i, t')) = firstPairValuationRatio w (subMemSubmodule a ζ (i, t)) := by
      by_cases httImpl : t' = t
      · rw [httImpl]
      · rw [oneIdentity_275 w δ a ζ hζ hs i t' t httImpl hr h,
          oneIdentity_275 w δ a ζ hζ hs i t t' (Ne.symm httImpl) h hr]
    unfold DisjointSubgroupEquivCondition at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem primrecSuccEqZero_123 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [primrecSucc]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity h1 h2, hx, hy, add_zero]

theorem primrecSuccEqZero_169 {x : Γ} (hx : primrecSucc x = 0) : primrecSucc x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_4 h1, hx, neg_zero]

theorem primrecSuccEqZero_114 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact primrecSuccEqZero_123 hx (primrecSuccEqZero_169 hy)

theorem primrecSuccEqZero_54 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := primrecSuccIdentity h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_123 ih hx

theorem primrecSuccEqZero_129 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem primrecSuccEqZero_128 {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [primrecSucc]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact primrecSuccEqZero_129 (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem nonnegativeNeZero_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) :
    pairedWronskianRatio D w b ≠ 0 := by
  unfold pairedWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero 2 (valueNeZero_605 w b h))
  have h1 : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem maxNonnegativeEqPow {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b)
    (h : logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 b) = logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2)) :
    maxNonnegative_3 D S.finsuppStrictBound S.δ0 b = (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2 := by
  have hw := S.hPrimrecSuccEqZero
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun i _ => hw _
  have hnn : primrecSucc (pairedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) (primrecSuccEqZero_54 hA 2)
  have hep : primrecSucc (maxWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun i _ => hw _) (primrecSuccEqZero_54 hA 2)
  have hem : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) hA
  have hnb : primrecSucc (eighthPowerGapRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (hw _) (primrecSuccEqZero_54 hA 8)
  have hpos : primrecSucc (weightedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_123 (primrecSuccEqZero_54 hep 4) (primrecSuccEqZero_54 hnb 2))
      (primrecSuccEqZero_123 (primrecSuccEqZero_54 hem 4)
        (primrecSuccEqZero_129 hnb (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54 hem 8))))
  have hz : primrecSucc (maxNonnegative_3 D S.finsuppStrictBound S.δ0 b) = 0 := by
    unfold maxNonnegative_3
    refine primrecSuccEqZero_129 (primrecSuccEqZero_129 (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hnn hep) 2) hpos) ?_
    split_ifs
    · exact primrecSuccEqZero_54 (hw _) 2
    · simp [primrecSucc]
  have hr : primrecSucc ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) = 0 :=
    primrecSuccEqZero_54 (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hem hep) 2)) 2
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hb.atTopAlgebraMap 0 1 (by decide)
  have nz : maxNonnegative_3 D S.finsuppStrictBound S.δ0 b ≠ 0 := by
    have h1 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (nonnegativeNeZero_3 D _ b (hb.ne 0) hp)
        (valueNeZero_425 D _ b (hb.ne 0) hp))
    have h2 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ maxNonnegative_3 D S.finsuppStrictBound S.δ0 b := by
      unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have finrankEqProd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (valueNeZero_678 _ b (hb.ne 0))
        (valueNeZero_425 D _ b (hb.ne 0) hp))))
  exact aEqB_16 nz finrankEqProd h (hz.trans hr.symm)

def IsAlgClosedCharZeroCondition_27 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), ValuationSubmonoidCondition → Choice → ForAllDataValCondition → z ^ 8 = -1 →
    SubMatrixRelEqCases D a → NumberFieldFinrankCondition_5 S a (algebraMap K F z) X →
    ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, t0)) →
    maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, t0)) =
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, t0)) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
    ¬ DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
    logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ^ 2) →
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) (S.finsuppStrictBound 2 * X))

theorem maxIdentity_149 (polynomialPadicAlgCl_2 : IsAlgClosedCharZeroCondition_27) (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hMatrixGt_2 : ¬ ((∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) ↔
      (∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)))) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  set ζ := algebraMap K F z with aevalInProof_102
  have hζ : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hζ hs
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ hs
  have hT0Impl := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, hq0Impl⟩ := h0
  obtain ⟨s1, hs1⟩ := (hT0Impl.2 d).2.2 i0 ⟨t0, hq0Impl⟩
  have e0 := ((hC0Impl (i0, t0)).2 hq0Impl).2.1
  have mvPolynomialInProof_20 := ((carrierInProof_16 (i0, s1)).2 hs1).2.1
  have x0 := ((hC0Impl (i0, t0)).2 hq0Impl).1
  have constantCoeffDivisibility := ((carrierInProof_16 (i0, s1)).2 hs1).1
  rw [iffMaxNonnegative hC S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hζ hs i0 t0 hq0Impl,
    iffMaxNonnegative hC (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ hs i0 s1 hs1] at hMatrixGt_2
  unfold DisjointSubgroupEquivCondition at hMatrixGt_2
  have hScNeZero : SubMatrixRelEqCases D (subMemSubmodule a ζ (i0, t0)) := (hC0Impl (i0, t0)).1
  have hDetFinThree_23 : SubMatrixRelEqCases D (subMemSubmodule a ζ (i0, s1)) := (carrierInProof_16 (i0, s1)).1
  have locInProof_68 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i0, s1))) =
      logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0))) := by
    rw [← x0, ← constantCoeffDivisibility]; exact (hT0Impl.2 d).2.1
  have hMaxNonnegativeDistinct : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0)) ≠ 0 := x0 ▸ hT0Impl.1
  have hMaxNonnegativeDistinct_2 : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i0, s1)) ≠ 0 := constantCoeffDivisibility ▸ (hT0Impl.2 d).1
  have sZ := iffOfFalse hMaxNonnegativeDistinct_2 hMaxNonnegativeDistinct locInProof_68
  have lem : logLeNatAbs (firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i0, s1))) = logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (maxInProof_111 (mapEqZeroSize S d) _).2
    · have filterIdentity_4 : subMemSubmodule a ζ (i0, s1) = existsFrameFlat (subMemSubmodule a ζ (i0, t0)) :=
        simpAllBIdentityEq a ζ i0 t0 s1 (Ne.symm hst)
      have existsNumberField_2 : subMemSubmodule a ζ (i0, t0) = existsFrameFlat (subMemSubmodule a ζ (i0, s1)) :=
        simpAllBIdentityEq a ζ i0 s1 t0 hst
      have key : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) = 1 ∧ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, s1)) = 1 := by
        by_cases hl : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) < 1
        · exfalso
          have hLdNonneg := oneStrictBound_86 S d _ hl
          by_cases hl' : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (qIdentity_28 (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' hLdNonneg))
          · have r := hs1
            rw [ToMultisetCondition, if_neg hl', ← existsNumberField_2] at r
            rw [r.1] at hLdNonneg
            exact lt_irrefl 1 hLdNonneg
        · have r := hq0Impl
          rw [ToMultisetCondition, if_neg hl, ← filterIdentity_4] at r
          exact ⟨le_antisymm (oneBound_324 _ _) (not_lt.mp hl), r.1⟩
      rw [(maxInProof_111 (mapEqZeroSize S d) _).2, key.1, key.2]
  have powBoundInProof_305 : logLeNatAbs (maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1))) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) := by
    rw [(detFinThree_5 D (mapEqZeroSize S d) _).2, detFinThreeEq_2 D S.finsuppStrictBound a ζ i0 s1 t0]
  have matrixInj_2 := valueNeZero_678 S.finsuppStrictBound _ (hScNeZero.ne 0)
  have hLeAntisymmIdentity_7 := valueNeZero_678 (S.w d) _ (hDetFinThree_23.ne 0)
  have hDetFinThree_10 := valueNeZero_425 D S.finsuppStrictBound _ (hScNeZero.ne 0) (hScNeZero.atTopAlgebraMap 0 1 (by decide))
  have hDetFinThree_18 := valueNeZero_425 D (S.w d) _ (hDetFinThree_23.ne 0) (hDetFinThree_23.atTopAlgebraMap 0 1 (by decide))
  have hValuationDistinct_39 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : AtTopCondition (S.w d 2) (S.finsuppStrictBound 2) := by rw [twoNeZeroSizeEq S d]; exact AtTopCondition.reflImpl _
  have matrixInProof_54 := (s2.mul (((iffOfFalse hLeAntisymmIdentity_7 matrixInj_2 lem).mul
    (iffOfFalse hDetFinThree_18 hDetFinThree_10 powBoundInProof_305)).pow 2)).pow 2
  have hPowDistinct_14 : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hValuationDistinct_39 (pow_ne_zero _ (mul_ne_zero matrixInj_2 hDetFinThree_10)))
  have oneNeZeroZeroLe : logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0))) =
      logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i0, t0))))
      (logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (xLtY hPowDistinct_14 l).le (detFinThreeLt sZ.symm matrixInProof_54.symm hPowDistinct_14 l).le) hMatrixGt_2
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (xLtY hMaxNonnegativeDistinct l))
        (not_le.mpr (detFinThreeLt matrixInProof_54.symm sZ.symm hMaxNonnegativeDistinct l))) hMatrixGt_2
  have hNotLtZero : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i0, s1))) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i0, s1)) * maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [locInProof_68, oneNeZeroZeroLe, matrixInProof_54.2]
  have pairIdentity : logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i0, t0))) (S.finsuppStrictBound 2 * X)) := by
    rw [e0, nonnegativeIdentity_6]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (maxNonnegativeEqPow S _ hScNeZero oneNeZeroZeroLe)) hd
  have fd : logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a ζ) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1)) * maxWronskianRatio D (S.w d) (subMemSubmodule a ζ (i0, s1))) (S.finsuppStrictBound 2 * X)) := by
    rw [mvPolynomialInProof_20, nonnegativeIdentity_6]
    split_ifs with hd
    · rfl
    · exact polynomialPadicAlgCl_2 K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB hq0Impl
        (maxNonnegativeEqPow S _ hScNeZero oneNeZeroZeroLe) hs1 hd hNotLtZero
  rw [fd, pairIdentity]
  exact maxIdentity_194 (nonnegativeInProof_3 S a ζ d i0 s1 t0)

namespace MaxMaxMaxCommPosbTheory_2

def equivPerm_38 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![equivPerm_6 D δ b, equivPerm_8 D δ ![b 0, b 2, b 1, b 3], equivPerm_8 D δ b]

def NonnegativeCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  SubMatrixRelEqCases D b ∧ (∀ i, w (b i) = maxCoordinateValuation w b) ∧ eighthPowerGapRatio w b ≤ w 4 ∧ pairedWronskianRatio D w b ≤ w 2 * maxWronskianRatio D w b ∧
    maxScaledMinorRatio D w δ b ≤ w 2 * maxWronskianRatio D w b

theorem zeroLeLeAntisymmLe {x y x' y' : Γ} (hx : AtTopCondition x x') (hy : AtTopCondition y y') (h0x : primrecSucc x' = 0)
    (hPrimrecSuccEqZero_9 : primrecSucc y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have hValueNonneg_37 : x' ≠ 0 := mt hx.1.mpr hx0
  have hSubtypeDistinct_2 : y' ≠ 0 := mt hy.1.mpr hy0
  have l : logLeNatAbs x' ≤ logLeNatAbs y' := by rw [← hx.2, ← hy.2]; exact negLeNegIffLogLeLogLe hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (xLtY hSubtypeDistinct_2 l).le
  · exact (aEqB_16 hValueNonneg_37 hSubtypeDistinct_2 l (h0x.trans hPrimrecSuccEqZero_9.symm)).le

theorem powEqMul_42 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := mulBoundInProof_5 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem subIdentity_311 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  rw [div_eq_mul_inv, mulBoundInProof_5 hx (inv_ne_zero hy), logInvEq hy]; ring

theorem hcAndMax {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (valuationInProof_93 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) b) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2)) :
    IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) ∧ DisjointSubgroupEquivCondition D S.finsuppStrictBound (S.δ d) b := by
  have hw := S.hPrimrecSuccEqZero
  have hcAnd := mapEqZeroSize S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact zeroLeLeAntisymmLe (hcAnd _) ((hcAnd _).mul ((hcAnd g).max (hcAnd h))) (hw _)
      (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_129 (hw _) (hw _))) (ap.add g h)
  · exact zeroLeLeAntisymmLe (hcAnd _) ((hcAnd _).mul ((hcAnd g).mul (hcAnd h))) (hw _)
      (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_123 (hw _) (hw _))) (ap.mul g h)
  · exact zeroLeLeAntisymmLe (hcAnd _) ((hcAnd _).mul (hcAnd _)) (hw _)
      (primrecSuccEqZero_123 (hw _) (hw _)) ap.prime
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hs.atTopAlgebraMap 0 1 (by decide)
  have he : firstPairValuationRatio S.finsuppStrictBound b ≠ 0 := valueNeZero_678 _ b (hs.ne 0)
  have hpz : maxWronskianRatio D S.finsuppStrictBound b ≠ 0 := valueNeZero_425 D _ b (hs.ne 0) hp
  have hnA : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := valueNeZero_605 _ b (hs.ne 0)
  have hn : eighthPowerGapRatio S.finsuppStrictBound b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have yEqElim : logLeNatAbs (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := mulBoundInProof_5 h1 h1
    rw [mul_one] at this; linarith
  have oneMemPow : primrecSucc (1 : Γ) = 0 := by simpa using hw 1
  have logLePow_5 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := yEqElim ▸ withZeroNeZeroIffExistsLt hw2Impl (hw _) oneMemPow h2
  have submoduleInProof_20 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hOneBound_37 : S.finsuppStrictBound 4 ≠ 0 := submoduleInProof_20 ▸ mul_ne_zero hw2Impl hw2Impl
  have hMulBoundIdentity_18 : logLeNatAbs (S.finsuppStrictBound 4) = 2 * logLeNatAbs (S.finsuppStrictBound 2) := by rw [submoduleInProof_20, mulBoundInProof_5 hw2Impl hw2Impl]; ring
  have hLe_93 : firstPairValuationRatio S.finsuppStrictBound b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ≠ 0 := mul_ne_zero he hpz
  have matrixInProof_54 : AtTopCondition ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2)
      ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) :=
    ((hcAnd 2).mul (((maxInProof_111 hcAnd b).mul (detFinThree_5 D hcAnd b)).pow 2)).pow 2
  have finrankEqProd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hw2Impl (pow_ne_zero _ hep))
  have hNeInProof : logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound b) ≠ logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound b ^ 8) := by
    intro e
    have hMaxEqLtOfLtOfLe : max (eighthPowerGapRatio S.finsuppStrictBound b) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have hmxImpl : logLeNatAbs (max (eighthPowerGapRatio S.finsuppStrictBound b) (S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound b ^ 8)) = logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound b) := by
      rw [maxIdentity_21 hn (mul_ne_zero hOneBound_37 hLe_93), mulBoundInProof_5 hOneBound_37 hLe_93, hMulBoundIdentity_18, ← e]
      exact max_eq_left (by linarith)
    have hDetFinThree_14 : weightedWronskianRatio D S.finsuppStrictBound b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) hMaxEqLtOfLtOfLe)
    have memOfValuationLeOne : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound b) = 4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound b) + 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound b) := by
      unfold weightedWronskianRatio
      rw [subIdentity_311 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) hMaxEqLtOfLtOfLe),
        mulBoundInProof_5 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), mulBoundInProof_5 (pow_ne_zero _ he) hMaxEqLtOfLtOfLe, hmxImpl,
        powEqMul_42 hpz, powEqMul_42 hn, powEqMul_42 he]
      rw [powEqMul_42 he] at e
      push_cast at e ⊢; linarith
    have lR : logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) =
        2 * logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound b) + 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound b) := by
      rw [powEqMul_42 (mul_ne_zero hw2Impl (pow_ne_zero _ hep)),
        mulBoundInProof_5 hw2Impl (pow_ne_zero _ hep),
        powEqMul_42 hep, mulBoundInProof_5 he hpz]
      push_cast; ring
    have placeValuationIdentity := maxInProof_109 D hcAnd b
    have hNatDegreeLeN : weightedWronskianRatio D (S.w d) b ≤ maxNonnegative_3 D (S.w d) (S.δ d) b := by
      unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
    have l := negLeNegIffLogLeLogLe (mt placeValuationIdentity.1.mp hDetFinThree_14) hNatDegreeLeN
    rw [placeValuationIdentity.2, valuationInProof_93, matrixInProof_54.2, memOfValuationLeOne, lR] at l
    linarith
  have hE : AtTopCondition (if eighthPowerGapRatio (S.w d) b < firstPairValuationRatio (S.w d) b ^ 8 then S.w d (equivPermLam_2 D (S.δ d) b) ^ 2 else 0)
      (if eighthPowerGapRatio S.finsuppStrictBound b < firstPairValuationRatio S.finsuppStrictBound b ^ 8 then S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b) ^ 2 else 0) := by
    have isUnitEqMul := detFinThree_4 hcAnd b
    have starIdentity_2 := (maxInProof_111 hcAnd b).pow 8
    rcases lt_or_gt_of_ne hNeInProof with l | l
    · rw [if_pos (detFinThreeLt isUnitEqMul.symm starIdentity_2.symm hLe_93 l), if_pos (xLtY hLe_93 l)]
      exact (hcAnd _).pow 2
    · rw [if_neg (not_lt.mpr (detFinThreeLt starIdentity_2.symm isUnitEqMul.symm hn l).le),
        if_neg (not_lt.mpr (xLtY hn l).le)]
      exact AtTopCondition.reflImpl 0
  have sZ : AtTopCondition (maxNonnegative_3 D (S.w d) (S.δ d) b) (maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b) := by
    unfold maxNonnegative_3
    exact ((((nonnegativeInProof_7 D hcAnd b).mul (detFinThree_5 D hcAnd b)).pow 2).max (maxInProof_109 D hcAnd b)).max hE
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun i _ => hw _
  have hnn : primrecSucc (pairedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) (primrecSuccEqZero_54 hA 2)
  have hValueNeZero_27 : primrecSucc (maxWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun i _ => hw _) (primrecSuccEqZero_54 hA 2)
  have hem : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (primrecSuccEqZero_129 (hw _) (hw _)) hA
  have hnb : primrecSucc (eighthPowerGapRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (hw _) (primrecSuccEqZero_54 hA 8)
  have hpos : primrecSucc (weightedWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_123 (primrecSuccEqZero_54 hValueNeZero_27 4) (primrecSuccEqZero_54 hnb 2))
      (primrecSuccEqZero_123 (primrecSuccEqZero_54 hem 4)
        (primrecSuccEqZero_129 hnb (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54 hem 8))))
  have hz : primrecSucc (maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b) = 0 := by
    unfold maxNonnegative_3
    refine primrecSuccEqZero_129 (primrecSuccEqZero_129 (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hnn hValueNeZero_27) 2) hpos) ?_
    split_ifs
    · exact primrecSuccEqZero_54 (hw _) 2
    · simp [primrecSucc]
  have hr : primrecSucc ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) ^ 2) = 0 :=
    primrecSuccEqZero_54 (primrecSuccEqZero_123 (hw _) (primrecSuccEqZero_54
      (primrecSuccEqZero_123 hem hValueNeZero_27) 2)) 2
  have nz : maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b ≠ 0 := by
    have h1 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (nonnegativeNeZero_3 D _ b (hs.ne 0) hp) hpz)
    have h3 : (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ maxNonnegative_3 D S.finsuppStrictBound (S.δ d) b := by
      unfold maxNonnegative_3; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold DisjointSubgroupEquivCondition
  exact le_of_eq (aEqB_16 nz finrankEqProd (by rw [← sZ.2, valuationInProof_93, matrixInProof_54.2]) (hz.trans hr.symm))

theorem detFinThree_10 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (valuationInProof_93 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) b) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2)) :
    IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) ∧ DisjointSubgroupEquivCondition D S.finsuppStrictBound (S.δ d) b :=
  hcAndMax S d b hs valuationInProof_93

theorem equivPermIdentity_37 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D (existsFrameFlat b) (δ ∘ existsFrameFlat b) k = deletedCoordinateMinor D b (δ ∘ b) (equivPerm_48 k) := by
  fin_cases k <;>
    simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, equivPerm_48, Fin.succAbove] <;> ring

theorem equivPermUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat b) = maxScaledMinorRatio D w δ b := by
  have h : scaledMinorValuationRatio D w δ (existsFrameFlat b) = fun k => scaledMinorValuationRatio D w δ b (equivPerm_48 k) := by
    funext k
    unfold scaledMinorValuationRatio scaledDifferentialMinor
    rw [univIdentityEquivPermEq_2, equivPermIdentity_37]
  unfold maxScaledMinorRatio
  rw [h]
  exact univIdentity_91 equivPerm_48 (scaledMinorValuationRatio D w δ b)

theorem equivPermLinearCombinationEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  have h : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold eighthPowerGapRatio
  rw [univIdentityEquivPermEq_2, h]

theorem nonnegativeIdentity_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [univIdentityEquivPermEq_2, max_comm]
  rfl

theorem xLeY_12 {x y : Γ} (hy : y ≠ 0) (subringIdentity_59 : primrecSucc x = 0) (hPrimrecSuccEqZero_6 : primrecSucc y = 0)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (xLtY hy l).le
  · exact (aEqB_16 hx hy l (subringIdentity_59.trans hPrimrecSuccEqZero_6.symm)).le

theorem algebraMapIdentity_557 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (h0 : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (q.1, t0)))
    (hd : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 ∧
             ToMultisetCondition D S.finsuppStrictBound (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ∨
      (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 ∧
        firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) <
          firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ∧
        scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2 ≤
          firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with aevalInProof_102
  have hζ : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a ζ S.small S.subgroupEquivIdentity hζ hs
  have hsbImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ (i, t)) := (hC0Impl (i, t)).1
  have hResidue_2 : SubMatrixRelEqCases D (subMemSubmodule a ζ (i, t0)) := (hC0Impl (i, t0)).1
  have hA0Impl : primrecSucc (maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ (i, t))) = 0 := primrecSuccEqZero_128 _ fun j _ => S.hPrimrecSuccEqZero _
  have matrixInj_2 := valueNeZero_678 S.finsuppStrictBound _ (hsbImpl.ne 0)
  have hDetFinThree_10 := valueNeZero_425 D S.finsuppStrictBound _ (hsbImpl.ne 0) (hsbImpl.atTopAlgebraMap 0 1 (by decide))
  have hDetFinThree_24 := valueNeZero_605 S.finsuppStrictBound _ (hsbImpl.ne 0)
  by_cases hl : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) < 1
  · right
    have httImpl : t = t0 := by
      by_contra httImpl
      have fl : subMemSubmodule a ζ (i, t0) = existsFrameFlat (subMemSubmodule a ζ (i, t)) := simpAllBIdentityEq a ζ i t t0 httImpl
      by_cases hAlgebraMapNeZero : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t0)) < 1
      · exact httImpl (congrArg Prod.snd (qIdentity_28 S.finsuppStrictBound a ζ hζ hs (i, t) (i, t0) hl hAlgebraMapNeZero))
      · have r := h0
        rw [ToMultisetCondition, if_neg hAlgebraMapNeZero, fl, bIdentity_40] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst httImpl
    have tendstoGtAtTop := h0
    rw [ToMultisetCondition, if_pos hl] at tendstoGtAtTop
    have hLdNonneg := oneStrictBound_86 S d _ hl
    have fractionRingAlgebraMap := hd
    rw [ToMultisetCondition, if_pos hLdNonneg] at fractionRingAlgebraMap
    refine ⟨hl, tendstoGtAtTop.1, ?_⟩
    by_cases hm : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) (subMemSubmodule a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have smImpl := detFinThree_11 D (mapEqZeroSize S d) (S.δ d) (subMemSubmodule a ζ (i, t)) 2
    have starIdentity_2 := (maxInProof_111 (mapEqZeroSize S d) (subMemSubmodule a ζ (i, t))).mul
      (detFinThree_5 D (mapEqZeroSize S d) (subMemSubmodule a ζ (i, t)))
    have hmdImpl : scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, t)) 2 ≠ 0 := mt smImpl.1.mp hm
    have l := negLeNegIffLogLeLogLe hmdImpl fractionRingAlgebraMap.2.le
    rw [smImpl.2, starIdentity_2.2] at l
    exact xLeY_12 (mul_ne_zero matrixInj_2 hDetFinThree_10)
      (primrecSuccEqZero_114 (S.hPrimrecSuccEqZero _) (primrecSuccEqZero_54 hA0Impl 3))
      (primrecSuccEqZero_123 (primrecSuccEqZero_114 (primrecSuccEqZero_129 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) hA0Impl)
        (primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun j _ => S.hPrimrecSuccEqZero _) (primrecSuccEqZero_54 hA0Impl 2)))
      l
  · left
    have he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) = 1 := le_antisymm (oneBound_324 _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have hAlgebraMapNeZero : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t0)) < 1 := by
      by_cases httImpl : t = t0
      · rw [← httImpl]; exact hl
      intro hAlgebraMapNeZero
      have fl : subMemSubmodule a ζ (i, t0) = existsFrameFlat (subMemSubmodule a ζ (i, t)) := simpAllBIdentityEq a ζ i t t0 httImpl
      have hLdNonneg := oneStrictBound_86 S d _ hAlgebraMapNeZero
      by_cases hl' : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ (i, t)) < 1
      · exact httImpl (congrArg Prod.snd (qIdentity_28 (S.w d) a ζ hζ hs (i, t) (i, t0) hl' hLdNonneg))
      · have r := hd
        rw [ToMultisetCondition, if_neg hl', ← fl] at r
        rw [r.1] at hLdNonneg
        exact lt_irrefl 1 hLdNonneg
    have tendstoGtAtTop := h0
    rw [ToMultisetCondition, if_neg hAlgebraMapNeZero] at tendstoGtAtTop
    have P : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a ζ (i, t))) = 1 ∧ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) < 1 ∧
        pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) ∧
        maxScaledMinorRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, t)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) := by
      by_cases httImpl : t = t0
      · rw [httImpl]; exact tendstoGtAtTop
      have fl : subMemSubmodule a ζ (i, t) = existsFrameFlat (subMemSubmodule a ζ (i, t0)) :=
        simpAllBIdentityEq a ζ i t0 t (Ne.symm httImpl)
      rw [fl, bIdentity_40, equivPermLinearCombinationEq _ _ hResidue_2.eq, nonnegativeIdentity_26,
        unfoldUnivIdentityEq_2, equivPermUnfoldEq]
      exact ⟨le_antisymm (oneBound_324 _ _) (not_lt.mp hAlgebraMapNeZero), tendstoGtAtTop.2.1, tendstoGtAtTop.2.2.1, tendstoGtAtTop.2.2.2⟩
    rw [ToMultisetCondition, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have hPowIdentity_600 : 0 < maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 hDetFinThree_24))
    have hN : 0 < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero hDetFinThree_10 (pow_ne_zero 3 hDetFinThree_24)))
    have h8Impl : S.finsuppStrictBound 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold maxScaledMinorRatio
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm hDetFinThree_10)))).mpr
      fun k _ => ?_
    have hk0Impl : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, t)) k < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold scaledMinorValuationRatio at hk0Impl ⊢
    rw [div_lt_iff₀ hPowIdentity_600] at hk0Impl ⊢
    have hsplit : scaledDifferentialMinor D (S.δ d) (subMemSubmodule a ζ (i, t)) k =
        (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a ζ (i, t)) k - scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (i, t)) k) +
          scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hk0Impl)
    exact lt_of_le_of_lt (subLePow_10 S d _ k) (mul_lt_of_lt_one_left hN h8Impl)

theorem ltOrEqOfLeHxEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem maxIdentity_266 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem nonnegativeInProof_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b ∧ eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8 ∧
      (firstPairValuationRatio w b < 1 → w (b 2) = maxCoordinateValuation w b ∧ w (b 3) = maxCoordinateValuation w b) ∧
      (firstPairValuationRatio w b = 1 → firstPairValuationRatio w (existsFrameFlat b) = 1 → eighthPowerGapRatio w b < 1 → ∀ i, w (b i) = maxCoordinateValuation w b) := by
  have hA : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hLamMembership : 0 < maxCoordinateValuation w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b (hs.ne 0)
  have hep : maxWronskianRatio D w b ≠ 0 := valueNeZero_425 D w b (hs.ne 0) (hs.atTopAlgebraMap 0 1 (by decide))
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : eighthPowerGapRatio w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := maxIdentity_266 w b
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold eighthPowerDifference; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have hz1Impl : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≤ maxNonnegative_3 D w δ b := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : weightedWronskianRatio D w b ≤ maxNonnegative_3 D w δ b := by
    unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold DisjointSubgroupEquivCondition at algebraMapInProof_156
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≤ (w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 := by
      have e : (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 =
          (w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 := by
        rw [mul_pow (firstPairValuationRatio w b), pow_two (maxWronskianRatio D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans hz1Impl algebraMapInProof_156
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * firstPairValuationRatio w b ^ 8 ≤ eighthPowerGapRatio w b
    · have hp := le_trans hz2 algebraMapInProof_156
      unfold weightedWronskianRatio at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : eighthPowerGapRatio w b * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) = maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * firstPairValuationRatio w b ^ 8 * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) =
          (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 * (firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b) := by
        have e8 : firstPairValuationRatio w b ^ 8 = firstPairValuationRatio w b ^ 4 * firstPairValuationRatio w b ^ 4 := by rw [← pow_add]
        rw [h4, e8]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold firstPairValuationRatio at h1
    rw [div_lt_one₀ hLamMembership] at h1
    have hm : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by
      rw [← hPowEqLtOfLeOfNe]
      unfold eighthPowerDifference
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact ltOrEqOfLeHxEq w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold firstPairValuationRatio at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [univIdentityEquivPermEq_2, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b at h2
    unfold eighthPowerGapRatio at h3
    rw [div_lt_one₀ (pow_pos hLamMembership 8)] at h3
    have p1 := ltOrEqOfLeHxEq w (hle 0) (hle 1) h1 h3
    rw [hPowEqLtOfLeOfNe] at h3
    have p2 := ltOrEqOfLeHxEq w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def toFunExp_2 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (logLeNatAbs x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : logLeNatAbs (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, ofLexIdentity_13]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, mulBoundInProof_5 hx hy, Real.exp_add]

theorem valueNonneg_301 (x : Γ) : 0 ≤ toFunExp_2 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (logLeNatAbs x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem valuePos_210 {x : Γ} (hx : x ≠ 0) : 0 < toFunExp_2 x := by
  show 0 < (if x = 0 then 0 else Real.exp (logLeNatAbs x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem mapZeroValueNonnegLe {x y : Γ} (h : x ≤ y) : toFunExp_2 x ≤ toFunExp_2 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact valueNonneg_301 y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (logLeNatAbs x)) ≤ (if y = 0 then 0 else Real.exp (logLeNatAbs y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (negLeNegIffLogLeLogLe hx h)

theorem maxIdentity_128 (x y : Γ) :
    toFunExp_2 (max x y) = max (toFunExp_2 x) (toFunExp_2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mapZeroValueNonnegLe h)]
  · rw [max_eq_left h, max_eq_left (mapZeroValueNonnegLe h)]

theorem xLeY_17 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0)
    (h : toFunExp_2 x ≤ toFunExp_2 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (valuePos_210 hx0))
  have h' : Real.exp (logLeNatAbs x) ≤ Real.exp (logLeNatAbs y) := by
    have e1 : toFunExp_2 x = Real.exp (logLeNatAbs x) := if_neg hx0
    have e2 : toFunExp_2 y = Real.exp (logLeNatAbs y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (xLtY hy0 hl).le
  · exact (aEqB_16 hx0 hy0 hl (hx.trans hy.symm)).le

theorem addLeMax_37 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    toFunExp_2 (w (x + y)) ≤ max (toFunExp_2 (w x)) (toFunExp_2 (w y)) := by
  rw [← maxIdentity_128]; exact mapZeroValueNonnegLe (Valuation.map_add _ _ _)

theorem subLeMax_29 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    toFunExp_2 (w (x - y)) ≤ max (toFunExp_2 (w x)) (toFunExp_2 (w y)) := by
  rw [← maxIdentity_128]; exact mapZeroValueNonnegLe (Valuation.map_sub _ _ _)

theorem mulBoundInProof_494 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem powBoundInProof_1895 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (mulBoundInProof_494 w δ hap (pow_ne_zero k hx) hx) ih

theorem symbolIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    scaledDifferentialMinor D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (coordinateWronskian D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold scaledDifferentialMinor deletedCoordinateMinor symbol lam coordinateWronskian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = detIsHomogeneous
  field_simp
  ring

theorem lamIdentity_126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (ofMulPow_2 : (2 : F) ≠ 0) (hAddLeArithmetic : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    equivPermLam_2 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero hAddLeArithmetic (pow_ne_zero 8 h1)
  have hg : eighthPowerDifference b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold eighthPowerDifference; field_simp
  have hbe : eighthPowerDifference b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold equivPermLam_2
  rw [hg, hbe]
  unfold symbol lam coordinateWronskian
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = detIsHomogeneous
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem univIdentity_88 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b) (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b)
    (hnn : pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b)
    (hm : toFunExp_2 (w (b 1)) = toFunExp_2 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) = w (coordinateWronskian D b 3 1) := by
  have hNeInProof := hs.ne
  have hb0Impl := hNeInProof 0
  have hb1 := hNeInProof 1
  have hDetFinThree_28 := hNeInProof 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ toFunExp_2 x := valueNonneg_301
  have ht1Impl : toFunExp_2 (w 2) < 1 := by
    by_contra hc
    have h := xLeY_17 (subgroupZMod_3 1) (subgroupZMod_3 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have ht0Impl : 0 ≤ toFunExp_2 (w 2) := hnon _
  have hn : 0 < toFunExp_2 (w (b 3)) := valuePos_210 (hw hDetFinThree_28)
  have hm0 : 0 < toFunExp_2 (w (b 0)) := valuePos_210 (hw hb0Impl)
  have hle0 : toFunExp_2 (w (b 0)) ≤ toFunExp_2 (w (b 3)) := by
    rw [coeffInProof_53]
    exact mapZeroValueNonnegLe (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, toFunExp_2 (w (coordinateWronskian D b j i)) = toFunExp_2 (w (coordinateWronskian D b i j)) := by
    intro i j
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hdiag : ∀ i, coordinateWronskian D b i i = 0 := fun i => by unfold coordinateWronskian; ring
  have hISupNonnegIdentity : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.atTopAlgebraMap 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have hPv := valuePos_210 hISupNonnegIdentity
  have hMaxBound_11 : max (toFunExp_2 (w (coordinateWronskian D b 0 1))) (toFunExp_2 (w (coordinateWronskian D b 2 3))) ≤
      toFunExp_2 (w 2) * (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 *
          toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) := by
    have h := mapZeroValueNonnegLe hnn
    unfold pairedWronskianRatio firstPairValuationRatio maxWronskianRatio at h
    rw [← coeffInProof_53] at h
    simp only [map_div₀, map_mul, map_pow, maxIdentity_128, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have hDivLeOneOfLeIdentity : toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3)) ≤ 1 := div_le_one_of_le₀ hle0
      hn.le
  have hmn0 : 0 < toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3)) := div_pos hm0 hn
  have hPowBound_94 : toFunExp_2 (w (coordinateWronskian D b 0 1)) ≤ toFunExp_2 (w 2) * toFunExp_2
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (hMaxBound_11.trans ?_)
    have : (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        hDivLeOneOfLeIdentity
    calc _ = toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (coordinateWronskian D b q.1 q.2)) *
          (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht0Impl hPv.le) this
  have hPowBound_93 : toFunExp_2 (w (coordinateWronskian D b 2 3)) ≤ toFunExp_2 (w 2) * toFunExp_2
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (hMaxBound_11.trans ?_)
    have : (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        hDivLeOneOfLeIdentity
    calc _ = toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (coordinateWronskian D b q.1 q.2)) *
          (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht0Impl hPv.le) this
  have hDetFinThree_41 : toFunExp_2 (w (b 3)) / toFunExp_2 (w (b 0)) * toFunExp_2 (w (coordinateWronskian D
      b 0 1)) ≤
      toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans hMaxBound_11
    have e : toFunExp_2 (w (b 3)) / toFunExp_2 (w (b 0)) * (toFunExp_2 (w 2) *
        (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 * toFunExp_2
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))) =
        toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
            b q.1 q.2)) * (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) := by
      field_simp
    calc _ ≤ toFunExp_2 (w (b 3)) / toFunExp_2 (w (b 0)) * (toFunExp_2 (w 2) *
          (toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3))) ^ 2 * toFunExp_2
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht0Impl hPv.le) hDivLeOneOfLeIdentity
  have hnnInProof_2 : toFunExp_2 (w (b 2)) = toFunExp_2 (w (b 3)) := by rw [hb2, coeffInProof_53]
  have hAddCommIdentity : toFunExp_2 (w (coordinateWronskian D b 1 2)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) := by
    have e : coordinateWronskian D b 1 2 = b 1 / b 3 * coordinateWronskian D b 3 2 + b 2 / b 3 * coordinateWronskian D b 1 3 := by
      unfold coordinateWronskian; field_simp; ring
    have u := addLeMax_37 w (b 1 / b 3 * coordinateWronskian D b 3 2) (b 2 / b 3 * coordinateWronskian D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, hnnInProof_2, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) hDivLeOneOfLeIdentity).trans hPowBound_93)
  have hLinearCombinationIdentity : toFunExp_2 (w (coordinateWronskian D b 0 3)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) := by
    have e : coordinateWronskian D b 0 3 = b 0 / b 1 * coordinateWronskian D b 1 3 + b 3 / b 1 * coordinateWronskian D b 0 1 := by
      unfold coordinateWronskian; field_simp; ring
    have u := addLeMax_37 w (b 0 / b 1 * coordinateWronskian D b 1 3) (b 3 / b 1 * coordinateWronskian D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right hDetFinThree_41))
  have hLinearCombinationIdentity_2 : toFunExp_2 (w (coordinateWronskian D b 0 2)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) := by
    have e : coordinateWronskian D b 0 2 = b 0 / b 1 * coordinateWronskian D b 1 2 + b 2 / b 1 * coordinateWronskian D b 0 1 := by
      unfold coordinateWronskian; field_simp; ring
    have u := addLeMax_37 w (b 0 / b 1 * coordinateWronskian D b 1 2) (b 2 / b 1 * coordinateWronskian D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, hnnInProof_2, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le hAddCommIdentity (le_max_of_le_right hDetFinThree_41))
  have hLtInProof_14 : toFunExp_2 (w (coordinateWronskian D b 0 1)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) :=
    le_max_of_le_right hPowBound_94
  have hProdsEqCardImageLe : toFunExp_2 (w (coordinateWronskian D b 2 3)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) :=
    le_max_of_le_right hPowBound_93
  have hSubEqValuation_2 : toFunExp_2 (w (coordinateWronskian D b 3 1)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1)))
      (toFunExp_2 (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      toFunExp_2 (w (coordinateWronskian D b i j)) ≤ max (toFunExp_2 (w (coordinateWronskian D b 3 1))) (toFunExp_2
          (w 2) * toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
  have hPle : toFunExp_2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≤
      toFunExp_2 (w (coordinateWronskian D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (coordinateWronskian D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right ht1Impl hPv]
  exact
    le_antisymm (Finset.sup_le fun q _ => xLeY_17 (subgroupZMod_3 _) (subgroupZMod_3 _)
      ((mapZeroValueNonnegLe (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ q))).trans hPle))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem powBoundInProof_1769 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (A : F) (detFinThree_26 : toFunExp_2 (w A) = 1)
    (detFinThree_22 : toFunExp_2 (w (A ^ 8 - 1)) ≤ toFunExp_2 (w 2) ^ 2) :
    toFunExp_2 (w (A ^ 4 - 1)) ≤ toFunExp_2 (w 2) ∧
      toFunExp_2 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ toFunExp_2
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ toFunExp_2 x := valueNonneg_301
  have ht1Impl : toFunExp_2 (w 2) < 1 := by
    by_contra hc
    have h := xLeY_17 (subgroupZMod_3 1) (subgroupZMod_3 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have ht0Impl : 0 ≤ toFunExp_2 (w 2) := hnon _
  have idealMembershipAddBound : toFunExp_2 (w 4) = toFunExp_2 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ toFunExp_2 (w (A - 1)) := by
      have h := mapZeroValueNonnegLe (not_lt.mp hc); rwa [map_one] at h
    have u1 := subLeMax_29 w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ toFunExp_2 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have primrecGtUnpair := subLeMax_29 w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, detFinThree_26, mul_one] at primrecGtUnpair
    have p2 : 1 ≤ toFunExp_2 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp primrecGtUnpair with h | h <;> nlinarith
    have u4 := subLeMax_29 w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, detFinThree_26, one_pow, mul_one] at u4
    have primrecGtPair : 1 ≤ toFunExp_2 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (toFunExp_2 (w (A - 1)) *
          toFunExp_2 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have e8 : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [e8, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at detFinThree_22
    have q1Impl := one_le_mul_of_one_le_of_one_le ha p1
    have q2Impl := one_le_mul_of_one_le_of_one_le q1Impl p2
    have q3Impl := one_le_mul_of_one_le_of_one_le q2Impl primrecGtPair
    nlinarith
  have hA1' : toFunExp_2 (w (A - 1)) ≤ 1 := by
    have h := mapZeroValueNonnegLe hA1.le; rwa [map_one] at h
  have hAddIdentity_134 : toFunExp_2 (w (A + 1)) ≤ 1 := by
    have u := addLeMax_37 w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le hA1' ht1Impl.le)
  have hy : toFunExp_2 (w (A ^ 4 - 1)) ≤ toFunExp_2 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := subLeMax_29 w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at detFinThree_22
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have hAlgebraMapMembership : toFunExp_2 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ toFunExp_2 (w 2) := by
    have h := mapZeroValueNonnegLe hE
    rw [maxIdentity_128, maxIdentity_128, idealMembershipAddBound,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ hA1' (hnon _) hAddIdentity_134
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, hAlgebraMapMembership⟩

theorem powBoundInProof_1205 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := mulBoundInProof_494 w δ hap (pow_ne_zero 8 hx) hy
  have v := powBoundInProof_1895 w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem powBoundInProof_1013 {t m n p s valuationLtOne_3 r a invPosCastPosLt e2 e3Impl Q : ℝ} (ht0Impl : 0 < t) (ht1Impl : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : valuationLtOne_3 ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (hZImpl : (m / n) ^ 4 * (p / (m * n)) * s ≤ max valuationLtOne_3 ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (hPowBound_94 : invPosCastPosLt ≤ t * (m / n) ^ 2 * p) (ha : a = invPosCastPosLt / (m * m)) (he2Impl : e2 ≤ t) (hExpIdentity_2 : e3Impl ≤ t)
    (hE2Nonneg_3 : 0 ≤ e2) (hValueNonneg_153 : 0 ≤ e3Impl)
    (hQ : Q ≤ max s (t ^ 2 * max (a * e3Impl) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (hZImpl.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine hPowBound_94.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have htlImpl : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * e3Impl ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' hExpIdentity_2 hValueNonneg_153 htlImpl).trans (mul_le_of_le_one_right htlImpl ht1Impl.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left he2Impl hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * e3Impl) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le hE2Nonneg_3)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem mulBoundInProof_330 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (hs : SubMatrixRelEqCases D b) (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b := by
  have hNeInProof := hs.ne
  have hb0Impl := hNeInProof 0
  have hb1 := hNeInProof 1
  have hDetFinThree_25 := hNeInProof 2
  have hDetFinThree_28 := hNeInProof 3
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := nonnegativeInProof_6 D w δ b hs algebraMapInProof_156
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < toFunExp_2 (w x) :=
    fun hx => valuePos_210 (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ toFunExp_2 x := valueNonneg_301
  have ht1Impl : toFunExp_2 (w 2) < 1 := by
    by_contra hc
    have h := xLeY_17 (subgroupZMod_3 1) (subgroupZMod_3 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have ht0Impl : 0 < toFunExp_2 (w 2) := hpos ofMulPow_2
  have idealMembershipAddBound : toFunExp_2 (w 4) = toFunExp_2 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < toFunExp_2 (w (b 3)) := hpos hDetFinThree_28
  have hm0 : 0 < toFunExp_2 (w (b 0)) := hpos hb0Impl
  have hm1 : 0 < toFunExp_2 (w (b 1)) := hpos hb1
  have hle0 : toFunExp_2 (w (b 0)) ≤ toFunExp_2 (w (b 3)) := by
    rw [coeffInProof_53]
    exact mapZeroValueNonnegLe (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have hEmNeZero : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b hb0Impl
  have hMulLeT_3 : toFunExp_2 (w (eighthPowerDifference b)) ≤ toFunExp_2 (w 2) ^ 2 *
      max (toFunExp_2 (w (b 0))) (toFunExp_2 (w (b 1))) ^ 8 := by
    have h := mapZeroValueNonnegLe hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rw [← coeffInProof_53] at h
    simp only [map_div₀, map_mul, map_pow, maxIdentity_128, idealMembershipAddBound] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : toFunExp_2 (w (b 1)) = toFunExp_2 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - eighthPowerDifference b := by unfold eighthPowerDifference; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + eighthPowerDifference b := by unfold eighthPowerDifference; ring
    have u1 := subLeMax_29 w (b 0 ^ 8) (eighthPowerDifference b)
    have u0 := addLeMax_37 w (b 1 ^ 8) (eighthPowerDifference b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (toFunExp_2 (w (b 0))) (toFunExp_2 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at hMulLeT_3
      have : toFunExp_2 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at hMulLeT_3
      have : toFunExp_2 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at hMulLeT_3

  have detFinThree_26 : toFunExp_2 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have hAddLeArithmetic : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have eXImpl : (b 0 / b 1) ^ 8 - 1 = eighthPowerDifference b / b 1 ^ 8 := by unfold eighthPowerDifference; field_simp
  have hClosedBallMembership : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [eXImpl]; exact div_ne_zero hAddLeArithmetic (pow_ne_zero 8 hb1)
  have detFinThree_22 : toFunExp_2 (w ((b 0 / b 1) ^ 8 - 1)) ≤ toFunExp_2 (w 2) ^ 2 := by
    rw [eXImpl, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact hMulLeT_3
  obtain ⟨hy, hAlgebraMapMembership⟩ := powBoundInProof_1769 (K := K) hR w δ h2 hap subgroupZMod_3 (b 0 / b 1) detFinThree_26 detFinThree_22
  have listHeightLog : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hDetFinThree_28
  have he1 := powBoundInProof_1205 w δ hap listHeightLog hClosedBallMembership
  have he2Impl : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := mulBoundInProof_494 w δ hap (div_ne_zero hb0Impl hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have hExpIdentity_2 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := mulBoundInProof_494 w δ hap listHeightLog hDetFinThree_28
    rwa [div_mul_cancel₀ _ hDetFinThree_28] at u

  have hsup := univIdentity_88 D w b h2 subgroupZMod_3 hs hb2 coeffInProof_53 hnn hm
  have hSymbol_8 : 0 < toFunExp_2 (w (coordinateWronskian D b 3 1)) := hpos (hs.atTopAlgebraMap 3 1 (by decide))
  have hlt : eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8 := by
    by_contra hc
    have h := mapZeroValueNonnegLe ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, idealMembershipAddBound] at h
    have hp := pow_pos (valuePos_210 hEmNeZero) 8
    have : toFunExp_2 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold DisjointSubgroupEquivCondition at algebraMapInProof_156
  have hz : w (equivPermLam_2 D δ b) ^ 2 ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 :=
    le_trans (by unfold maxNonnegative_3; rw [if_pos hlt]; exact le_max_right _ _) algebraMapInProof_156
  have hem : toFunExp_2 (firstPairValuationRatio w b) = toFunExp_2 (w (b 0)) / toFunExp_2 (w (b 3)) :=
      by
    unfold firstPairValuationRatio; rw [← coeffInProof_53, map_div₀, maxIdentity_128, hm, max_self]
  have hep : toFunExp_2 (maxWronskianRatio D w b) = toFunExp_2 (w (coordinateWronskian D b 3 1)) / toFunExp_2 (w
      (b 3)) ^ 2 := by
    unfold maxWronskianRatio; rw [hsup, ← coeffInProof_53, map_div₀, map_pow]
  have hMulBound_70 : toFunExp_2 (w (equivPermLam_2 D δ b)) ≤ toFunExp_2 (w 2) * (toFunExp_2 (w (b
      0)) / toFunExp_2 (w (b 3)) *
      (toFunExp_2 (w (coordinateWronskian D b 3 1)) / toFunExp_2 (w (b 3)) ^ 2)) ^ 2 := by
    have h := mapZeroValueNonnegLe hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg ht0Impl.le (sq_nonneg _)) two_ne_zero).mp h
  have hMaxBound_11 : toFunExp_2 (w (coordinateWronskian D b 0 1)) ≤ toFunExp_2 (w 2) * (toFunExp_2 (w (b
      0)) / toFunExp_2 (w (b 3))) ^ 2 *
      toFunExp_2 (w (coordinateWronskian D b 3 1)) := by
    have h := mapZeroValueNonnegLe hnn
    unfold pairedWronskianRatio firstPairValuationRatio maxWronskianRatio at h
    rw [hsup, ← coeffInProof_53] at h
    simp only [map_div₀, map_mul, map_pow, maxIdentity_128, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : toFunExp_2 (w (lam D b)) = toFunExp_2 (w (coordinateWronskian D b 3 1)) / (toFunExp_2
      (w (b 0)) * toFunExp_2 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : toFunExp_2 (w (coordinateWronskian D b 1 0 / (b 0 * b 1))) =
      toFunExp_2 (w (coordinateWronskian D b 0 1)) / (toFunExp_2 (w (b 0)) * toFunExp_2 (w (b 0)))
          := by
    rw [show coordinateWronskian D b 1 0 = -coordinateWronskian D b 0 1 by unfold coordinateWronskian; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have hAddEqEq := mapZeroValueNonnegLe he1
  have hDetFinThree_8 := mapZeroValueNonnegLe he2Impl
  have hDetFinThree_32 := mapZeroValueNonnegLe hExpIdentity_2
  have hI2 := lamIdentity_126 D δ b hb1 hDetFinThree_28 ofMulPow_2 hAddLeArithmetic
  have hI1 := symbolIdentity_2 D δ b hb0Impl hb1 hDetFinThree_28
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = mvPolynomialInProof_18 at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 hAlgebraMapMembership
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 hAddEqEq
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 hDetFinThree_8
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = e3Impl at hI1 hDetFinThree_32
  have hZImpl : toFunExp_2 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * mvPolynomialInProof_18)) ≤
      max (toFunExp_2 (w (equivPermLam_2 D δ b))) (toFunExp_2 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := subLeMax_29 w (equivPermLam_2 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : toFunExp_2 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      toFunExp_2 (w 2) := by
    have u := addLeMax_37 w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := addLeMax_37 w ((b 0 / b 1) ^ 4 - 1) E
    have x : toFunExp_2 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ toFunExp_2 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ ht0Impl]
      have := mul_le_mul detFinThree_22 hAddEqEq (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy hAlgebraMapMembership)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at hZImpl

  have hM : toFunExp_2 (w (-mvPolynomialInProof_18 + 4 * (coordinateWronskian D b 1 0 / (b 0 * b 1) * e3Impl - lam D b * e2))) ≤
      max (toFunExp_2 (w mvPolynomialInProof_18)) (toFunExp_2 (w 2) ^ 2 * max (toFunExp_2 (w (coordinateWronskian D b
          1 0 / (b 0 * b 1))) *
        toFunExp_2 (w e3Impl)) (toFunExp_2 (w (lam D b)) * toFunExp_2 (w e2))) := by
    have u := addLeMax_37 w (-mvPolynomialInProof_18) (4 * (coordinateWronskian D b 1 0 / (b 0 * b 1) * e3Impl - lam D b * e2))
    have v := subLeMax_29 w (coordinateWronskian D b 1 0 / (b 0 * b 1) * e3Impl) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, idealMembershipAddBound] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold scaledMinorValuationRatio firstPairValuationRatio maxWronskianRatio
  rw [hsup, ← coeffInProof_53]
  refine xLeY_17 (primrecSuccEqZero_114 (subgroupZMod_3 _) (primrecSuccEqZero_54 (subgroupZMod_3 _) 3))
    (primrecSuccEqZero_123 (primrecSuccEqZero_123 (subgroupZMod_3 2) (primrecSuccEqZero_114
      (primrecSuccEqZero_129 (subgroupZMod_3 _) (subgroupZMod_3 _)) (subgroupZMod_3 _))) (primrecSuccEqZero_114 (subgroupZMod_3 _)
        (primrecSuccEqZero_54 (subgroupZMod_3 _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, maxIdentity_128, hm, max_self]
  exact powBoundInProof_1013 ht0Impl ht1Impl hm0 hn hle0 hSymbol_8 hRb hMulBound_70 hZImpl hMaxBound_11 rfl hDetFinThree_8 hDetFinThree_32
    (hnon _) (hnon _) hM

theorem mulBoundInProof_464 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b := by
  exact mulBoundInProof_330 hR D w δ b h2 hap subgroupZMod_3 hs hb2 coeffInProof_53 algebraMapInProof_156

theorem maxBound_185 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem powIdentity_1097 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (hu : ∀ i, w (b i) = maxCoordinateValuation w b) (h2 : w 2 < 1) (hnn : pairedWronskianRatio D w b ≤ w 2 * maxWronskianRatio D w b) :
    w (coordinateWronskian D b 3 1) = maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
  have hn0Impl : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hn2 : maxCoordinateValuation w b ^ 2 ≠ 0 := pow_ne_zero 2 hn0Impl
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 = M := by rw [maxWronskianRatio, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have hM0Impl : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (valueNeZero_425 D w b (hs.ne 0) (hs.atTopAlgebraMap 0 1 (by decide))) hn2
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hsmImpl : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [pairedWronskianRatio, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have hMBound_9 : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr hM0Impl) h2
  have h01Impl : w (coordinateWronskian D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) hsmImpl) hMBound_9
  have h23 : w (coordinateWronskian D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) hsmImpl) hMBound_9
  have hMulMemAdjoin : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := fun i j => by
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by unfold coordinateWronskian; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h8Impl
  have hc : ∀ i, w (b i ^ 7) = maxCoordinateValuation w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have hcnImpl : ∀ i, w (-(b i ^ 7)) = maxCoordinateValuation w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have hPowEqPowPos_6 : maxCoordinateValuation w b ^ 7 ≠ 0 := pow_ne_zero 7 hn0Impl
  have hPowBound_74 : w (coordinateWronskian D b 3 0) < M := by
    have e : b 0 ^ 7 * coordinateWronskian D b 3 0 = b 1 ^ 7 * coordinateWronskian D b 3 1 + b 2 ^ 7 * coordinateWronskian D b 3 2 := by
      unfold coordinateWronskian; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (maxBound_185 w hPowEqPowPos_6 e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [hMulMemAdjoin]; exact h23
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) < M := by
    have e : b 2 ^ 7 * coordinateWronskian D b 0 2 = b 3 ^ 7 * coordinateWronskian D b 0 3 + -(b 1 ^ 7) * coordinateWronskian D b 0 1 := by
      unfold coordinateWronskian; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (maxBound_185 w hPowEqPowPos_6 e (hc 2) (hc 3) (hcnImpl 1)) (max_lt ?_ h01Impl)
    rw [hMulMemAdjoin]; exact hPowBound_74
  have h12 : w (coordinateWronskian D b 1 2) < M := by
    have e : b 2 ^ 7 * coordinateWronskian D b 1 2 = b 3 ^ 7 * coordinateWronskian D b 1 3 + b 0 ^ 7 * coordinateWronskian D b 1 0 := by
      unfold coordinateWronskian; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (maxBound_185 w hPowEqPowPos_6 e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [hMulMemAdjoin]; exact hlt
    · rw [hMulMemAdjoin]; exact h01Impl
  have hdiag : ∀ i, w (coordinateWronskian D b i i) < M := fun i => by
    rw [show coordinateWronskian D b i i = 0 by unfold coordinateWronskian; ring, w.map_zero]; exact zero_lt_iff.mpr hM0Impl
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact h01Impl | exact hAddSubgroupBound | exact h12 | exact h23 | exact hPowBound_74 | exact hlt
      | (rw [hMulMemAdjoin]; exact h01Impl) | (rw [hMulMemAdjoin]; exact hAddSubgroupBound) | (rw [hMulMemAdjoin]; exact h12)
      | (rw [hMulMemAdjoin]; exact h23) | (rw [hMulMemAdjoin]; exact hPowBound_74) | (rw [hMulMemAdjoin]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
  have := hallImpl q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem mulBoundInProof_372 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hu : ∀ i, w (b i) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    scaledMinorValuationRatio D w δ b 0 ≤ w 2 * maxWronskianRatio D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hNonnegative_2, hNonnegative, -, -⟩ := nonnegativeInProof_6 D w δ b hs algebraMapInProof_156
  have hn0Impl : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hem : firstPairValuationRatio w b = 1 := by rw [firstPairValuationRatio, hu 0, hu 1, max_self, div_self hn0Impl]
  simp only [hem, one_pow, mul_one] at hNonnegative_2 hNonnegative
  have hP := powIdentity_1097 D w b hs hu h2 hNonnegative_2
  have hE0 : maxWronskianRatio D w b ≠ 0 := valueNeZero_425 D w b (hs.ne 0) (hs.atTopAlgebraMap 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, maxCoordinateValuation w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxWronskianRatio D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at hn0Impl
  rw [hE] at hE0 hNonnegative_2 hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0Impl
  have memComplSingletonIff : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have h8Impl : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have hExpEqGcongr : w 4 < 1 := lt_of_le_of_lt h42 h2
  have hPowEqBy_741 : w (coordinateWronskian D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := hNonnegative_2
    rw [pairedWronskianRatio, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show coordinateWronskian D b 3 2 = -coordinateWronskian D b 2 3 by unfold coordinateWronskian; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have coeffInProof_53 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self hn0Impl]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self hn0Impl]
  have hValuationEqOne : D u = coordinateWronskian D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, coordinateWronskian]
    field_simp
  have hDv : D v = coordinateWronskian D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, coordinateWronskian]
    field_simp
  have hDetFinThree_20 : w (D u) = E := by
    rw [hValuationEqOne, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have hMulEqBy_150 : w (D v) ≤ w 2 * E := by
    rw [hDv, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact hPowEqBy_741
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : eighthPowerDifference b = W * b 3 ^ 8 := by
    rw [eighthPowerDifference, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 coeffInProof_53), one_mul]
    linear_combination hs.eq
  have hPolynomialGtAlgebraMap : W ≠ 0 := by
    have h : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have hWBound : w W ≤ w 4 := by
    have h := hNonnegative
    rw [eighthPowerGapRatio, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 hn0Impl)] at h
    exact h
  have hPowEqBy_572 : w (equivPermLam_2 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := algebraMapInProof_156
    unfold DisjointSubgroupEquivCondition maxNonnegative_3 at hd
    have hPowEqOnePow_2 : eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt hNonnegative hExpEqGcongr
    rw [if_pos hPowEqOnePow_2, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have hubImpl : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ coeffInProof_53]
  have hPowIdentity_560 : equivPermLam_2 D δ b = coordinateWronskian D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : eighthPowerDifference b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 coeffInProof_53)]
    rw [equivPermLam_2, hg, ← hu', symbol, lam, hbe, hY', hubImpl]
    field_simp
  have hLamIdentity_11 : w Y ≤ w 2 ^ 2 * E := by
    have h := hPowEqBy_572
    rw [hPowIdentity_560, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero memComplSingletonIff hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero hE0 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have hc4Impl : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, hc4Impl, one_mul, one_mul, one_mul]
    rw [h'] at hWBound
    exact absurd hWBound (not_le.mpr hExpEqGcongr)
  have hPowEqAlgebraMap : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd hWBound (not_le.mpr hlt)
  obtain ⟨-, hAlgebraMapMemO⟩ := hR K F w δ h2 hap
  have hr := hAlgebraMapMemO v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans hWBound h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le hPowEqAlgebraMap hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have hMulBound_36 : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have hDW : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have hidImpl : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', hMulBound_36, hDW]; ring
  have hValuationIdentity_7 : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← hidImpl, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, h8Impl, w.map_mul, w.map_mul,
      hDetFinThree_20] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le hLamIdentity_11 ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 memComplSingletonIff))).mp h'
  obtain ⟨e1, hE1Bound⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, hExpEqBy⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have hMulEqBy_233 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← hubImpl, ← hE1Bound, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ coeffInProof_53]
  have hMulEqBy_201 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← hExpEqBy, hwv, hw 3, one_mul] at h
    exact h
  have hminImpl : deletedCoordinateMinor D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', hE1Bound, hExpEqBy, hValuationEqOne, hDv]
    subst hu' hv'
    unfold deletedCoordinateMinor coordinateWronskian
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have hE2Impl : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have hT2Impl : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, hDetFinThree_20]; exact mul_le_mul' le_rfl hMulEqBy_201
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' hMulEqBy_150 hMulEqBy_233) hE2Impl
  rw [hE]
  unfold scaledMinorValuationRatio scaledDifferentialMinor
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hn0Impl)), hminImpl, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl hValuationIdentity_7
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hT2Impl)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem maxBound_153 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem valuationMapNegEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
  have e : coordinateWronskian D b j i = -coordinateWronskian D b i j := by simp only [coordinateWronskian]; ring
  rw [e, Valuation.map_neg]

theorem mulEqAdd_90 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    coordinateWronskian D b 3 1 * deletedCoordinateMinor D b c 1 = coordinateWronskian D b 3 0 * deletedCoordinateMinor D b c 0 + coordinateWronskian D b 3 2 * deletedCoordinateMinor D b c 2 ∧
      coordinateWronskian D b 1 3 * deletedCoordinateMinor D b c 3 = coordinateWronskian D b 1 0 * deletedCoordinateMinor D b c 0 + coordinateWronskian D b 1 2 * deletedCoordinateMinor D b c 2 := by
  simp only [coordinateWronskian, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem maxBound_109 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (deletedCoordinateMinor D b (δ ∘ b) k) ≤
      max (w (deletedCoordinateMinor D b (δ ∘ b) i)) (w (deletedCoordinateMinor D b (δ ∘ b) j))) :
    scaledMinorValuationRatio D w δ b k ≤ max (scaledMinorValuationRatio D w δ b i) (scaledMinorValuationRatio D w δ b j) := by
  have key : ∀ l, scaledMinorValuationRatio D w δ b l = w 4 * w (deletedCoordinateMinor D b (δ ∘ b) l) * (maxCoordinateValuation w b ^ 3)⁻¹ := fun l => by
    simp only [scaledMinorValuationRatio, scaledDifferentialMinor, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem maxBound_134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (hu : ∀ i, w (b i) = maxCoordinateValuation w b) (hnn : pairedWronskianRatio D w b < maxWronskianRatio D w b) :
    scaledMinorValuationRatio D w δ b 1 ≤ max (scaledMinorValuationRatio D w δ b 0) (scaledMinorValuationRatio D w δ b 2) ∧
      scaledMinorValuationRatio D w δ b 3 ≤ max (scaledMinorValuationRatio D w δ b 0) (scaledMinorValuationRatio D w δ b 2) := by
  have hu0 : maxCoordinateValuation w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have hbnImpl : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have equivPerm := valuationMapNegEq_9 D w b
  set s := max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) with hs_defImpl
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with consInProof_35
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : maxWronskianRatio D w b ≤ pairedWronskianRatio D w b := by
      simp only [maxWronskianRatio, pairedWronskianRatio, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    refine (maxBound_153 w (hbnImpl 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := coordinateWronskian D b 1 3) (Z := coordinateWronskian D b 0 1) (by simp only [coordinateWronskian]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    refine (maxBound_153 w (hbnImpl 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := coordinateWronskian D b 1 3) (Z := coordinateWronskian D b 3 2) (by simp only [coordinateWronskian]; ring)).trans ?_
    rw [equivPerm 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    refine (maxBound_153 w (hbnImpl 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := coordinateWronskian D b 0 3) (Z := coordinateWronskian D b 3 2) (by simp only [coordinateWronskian]; ring)).trans ?_
    rw [equivPerm 2 3]
    exact max_le hAddNeZero_2 (le_max_of_le_right (le_max_right _ _))
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ max (w (coordinateWronskian D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (coordinateWronskian D b 1 3) ≤ max (w (coordinateWronskian D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (coordinateWronskian D b i i) = 0 := fun i => by simp [coordinateWronskian]
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ max (w (coordinateWronskian D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound
      | (rw [equivPerm]; first | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound)
      | (rw [hdiag]; exact zero_le)
  have hSLeMul : S ≤ max (w (coordinateWronskian D b 1 3)) s := Finset.sup_le fun q _ => hallImpl q.1 q.2
  have hPowEqLeSelfPow_10 : S ≤ w (coordinateWronskian D b 1 3) := by
    rcases le_max_iff.mp hSLeMul with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ w (coordinateWronskian D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans hPowEqLeSelfPow_10
  have hP0 : w (coordinateWronskian D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le hPowEqLeSelfPow_10).ne'
  obtain ⟨e1, e3Impl⟩ := mulEqAdd_90 D b (δ ∘ b)
  have m1 := maxBound_153 w (by rw [equivPerm]; exact hP0) (by rw [equivPerm 1 3]; exact hle 3 0)
    (by rw [equivPerm 1 3]; exact hle 3 2) e1
  have maxLeMaxRightMap := maxBound_153 w hP0 (hle 1 0) (hle 1 2) e3Impl
  exact ⟨maxBound_109 D w δ b 0 2 1 m1, maxBound_109 D w δ b 0 2 3 maxLeMaxRightMap⟩

theorem pIdentity_67 {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (hvImpl : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra hNeInProof
  have hlt : w x < P := lt_of_le_of_ne hx hNeInProof
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, hvImpl, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, hvImpl, hy] at hz
  exact lt_irrefl _ hz

theorem maxIdentity_276 {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem powEqEquivPerm_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have h8Impl : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ h8Impl (by linear_combination hd)
  unfold coordinateWronskian eighthPowerDifference
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem maxIdentity_74 (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem maxIdentity_117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : NonnegativeCondition D w δ b) :
    max (maxCoordinateValuation w b * w (equivPerm_6 D δ b)) (w 4 * maxWronskianRatio D w b ^ 2) =
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * maxWronskianRatio D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have inlInr : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hN
  have hpleImpl : ∀ i j,
      w (coordinateWronskian D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := maxCoordinateValuation w b with hXIdentity_2
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with hPdef
  have hep : maxWronskianRatio D w b = P / N ^ 2 := rfl
  have hPowEqDivMulCancel_4 : maxWronskianRatio D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hMaxIdentity_26 : 0 < w (coordinateWronskian D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le hMaxIdentity_26 (hpleImpl 0 1)
  have hM : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold pairedWronskianRatio at h
    rw [div_le_iff₀ (pow_pos inlInr 2), mul_assoc, hPowEqDivMulCancel_4] at h
    exact h
  have hRootNeValuation : (2 : F) ≠ 0 := by
    intro e
    have : w (coordinateWronskian D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd hMaxIdentity_26 (not_lt.mpr this)
  have hMulEqMulLtOfLtOneLeft_2 : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have h01Impl : w (coordinateWronskian D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt hMulEqMulLtOfLtOneLeft_2
  have h23 : w (coordinateWronskian D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt hMulEqMulLtOfLtOneLeft_2
  have hsym : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
    intro i j
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hlinImpl : ∀ i j k, b i * coordinateWronskian D b j k - b j * coordinateWronskian D b i k = -(b k * coordinateWronskian D b i j) := by
    intro i j k; unfold coordinateWronskian; ring
  have finsuppSingle_53 : ∀ i j k, w (coordinateWronskian D b i j) < P → w (-(b k * coordinateWronskian D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h inlInr
  have h13 : w (coordinateWronskian D b 1 3) = P := by
    by_contra hNeInProof
    have hLogEqLogPos_7 : w (coordinateWronskian D b 1 3) < P := lt_of_le_of_ne (hpleImpl 1 3) hNeInProof
    have hByIdentity_516 : w (coordinateWronskian D b 0 3) < P := by
      refine lt_of_le_of_ne (hpleImpl 0 3) fun e => hNeInProof ?_
      refine pIdentity_67 w (hpleImpl 1 3) e (hu 0) (hu 1) hN ?_
      rw [hlinImpl 0 1 3]; exact finsuppSingle_53 0 1 3 h01Impl
    have hByIdentity_451 : w (coordinateWronskian D b 0 2) < P := by
      refine lt_of_le_of_ne (hpleImpl 0 2) fun e => ?_
      have e' : w (coordinateWronskian D b 2 0) = P := by rwa [hsym]
      have := pIdentity_67 w (hpleImpl 3 0) e' (hu 2) (hu 3) hN
        (by rw [hlinImpl 2 3 0]; exact finsuppSingle_53 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt hByIdentity_516)
    have hLogEqLogLeSelf : w (coordinateWronskian D b 1 2) < P := by
      refine lt_of_le_of_ne (hpleImpl 1 2) fun e => ?_
      have e' : w (coordinateWronskian D b 2 1) = P := by rwa [hsym]
      have := pIdentity_67 w (hpleImpl 3 1) e' (hu 2) (hu 3) hN
        (by rw [hlinImpl 2 3 1]; exact finsuppSingle_53 2 3 1 h23)
      rw [hsym] at this
      exact hNeInProof this
    have hallImpl : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [coordinateWronskian, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => hallImpl q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (scaledDifferentialMinor D δ b 0) ≤ w 2 * maxWronskianRatio D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold scaledMinorValuationRatio at h
    rwa [div_le_iff₀ (pow_pos inlInr 3)] at h
  have hbe : w (eighthPowerDifference b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    rwa [div_le_iff₀ (pow_pos inlInr 8)] at h
  have hkeyImpl : w (coordinateWronskian D b 2 3) < w (coordinateWronskian D b 0 1) → w (coordinateWronskian D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3) < N ^ 8 * w (coordinateWronskian D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos inlInr 8)
    have g2 : w (eighthPowerDifference b * coordinateWronskian D b 1 3) < N ^ 8 * w (coordinateWronskian D b 0 1) := by
      rw [map_mul, h13]
      calc w (eighthPowerDifference b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (coordinateWronskian D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos inlInr 8)
    have continuousLinearMapInProof := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - eighthPowerDifference b * coordinateWronskian D b 1 3 = b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 := by
      rw [← powEqEquivPerm_12 D b hs hRootNeValuation]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at continuousLinearMapInProof
    exact lt_irrefl _ continuousLinearMapInProof
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [maxIdentity_74, maxIdentity_74]
  have eA : N * w (equivPerm_6 D δ b) * N ^ 6 =
      w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) := by
    unfold equivPerm_6
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have cardInProof_2 : w 4 * maxWronskianRatio D w b ^ 2 * N ^ 6 = (w 4 * maxWronskianRatio D w b * N ^ 2) * (maxWronskianRatio D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : pairedWronskianRatio D w b * maxWronskianRatio D w b * N ^ 6 =
      max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) * (maxWronskianRatio D w b * N ^ 4) := by
    unfold pairedWronskianRatio
    calc max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / N ^ 2 * maxWronskianRatio D w b * N ^ 6
        = max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / N ^ 2 * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) * (maxWronskianRatio D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, cardInProof_2, eB]
  have hz : w (scaledDifferentialMinor D δ b 0 ^ 2) ≤ w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
    rw [map_pow]
    calc w (scaledDifferentialMinor D δ b 0) ^ 2 ≤ (w 2 * maxWronskianRatio D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [maxIdentity_276 w hz]
  have hY : w (b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) = w (coordinateWronskian D b 2 3) * (maxWronskianRatio D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← hPowEqDivMulCancel_4]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (coordinateWronskian D b 0 1) * (maxWronskianRatio D w b * N ^ 4) ≤
        w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
      calc w (coordinateWronskian D b 0 1) * (maxWronskianRatio D w b * N ^ 4) ≤ w 4 * P * (maxWronskianRatio D w b * N ^ 4) :=
            mul_le_mul_left (hkeyImpl hlt) _
        _ = w 4 * maxWronskianRatio D w b * N ^ 2 * (maxWronskianRatio D w b * N ^ 4) := by
          rw [← hPowEqDivMulCancel_4]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem powIdentity_582 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h8Impl : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ h8Impl
  linear_combination h

theorem powEqEquivPerm_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * coordinateWronskian D b 0 1 + b 2 ^ 7 * coordinateWronskian D b 1 2 - b 3 ^ 7 * coordinateWronskian D b 1 3 = 0 ∧
      b 0 ^ 7 * coordinateWronskian D b 0 2 - b 1 ^ 7 * coordinateWronskian D b 1 2 - b 3 ^ 7 * coordinateWronskian D b 2 3 = 0 ∧
      b 1 ^ 7 * coordinateWronskian D b 0 1 + b 2 ^ 7 * coordinateWronskian D b 0 2 - b 3 ^ 7 * coordinateWronskian D b 0 3 = 0 ∧
      b 0 ^ 7 * coordinateWronskian D b 0 3 - b 1 ^ 7 * coordinateWronskian D b 1 3 - b 2 ^ 7 * coordinateWronskian D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * coordinateWronskian D b 2 3 - b 0 ^ 7 * b 3 * coordinateWronskian D b 0 1 = eighthPowerDifference b * coordinateWronskian D b 1 3 := by
  simp only [coordinateWronskian, eighthPowerDifference]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem mBound_43 (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (h01Impl : f 0 1 ≤ m) (hAddSubgroupBound : f 0 2 ≤ m) (hAddNeZero_2 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem maxIdentity_123 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem divLeIffZeroLtIffLe {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem maxIdentity_76 {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (divLeIffZeroLtIffLe (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem maxIdentity_202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : NonnegativeCondition D w δ b) :
    max (maxCoordinateValuation w b * w (equivPerm_8 D δ b)) (w 4 * maxWronskianRatio D w b ^ 2) =
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * maxWronskianRatio D w b ^ 2) ∧
      max (maxCoordinateValuation w b * w (equivPerm_8 D δ ![b 0, b 2, b 1, b 3])) (w 4 * maxWronskianRatio D w b ^ 2) =
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * maxWronskianRatio D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : maxCoordinateValuation w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have hNLeP : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have hOneBound_37 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : maxWronskianRatio D w b = E / maxCoordinateValuation w b ^ 2 := by rw [hE]; rfl
  have hNonnegativeEqMax : pairedWronskianRatio D w b = max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) / maxCoordinateValuation w b ^ 2 := rfl
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hE0 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr hE0) h2
  have hsmImpl : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [hNonnegativeEqMax, hep, div_le_iff₀ (pow_pos hNLeP 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans hsmImpl
  have h23 : w (coordinateWronskian D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans hsmImpl
  have hAddLeArithmetic : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hEquivPermEqLtTrans : w (eighthPowerDifference b) / maxCoordinateValuation w b ^ 8 ≤ w 4 := hnb
  have hRootNeValuation : (2 : F) ≠ 0 := by
    intro h
    apply hAddLeArithmetic
    rw [← Valuation.zero_iff w]
    have h' : w (eighthPowerDifference b) ≤ w 4 * maxCoordinateValuation w b ^ 8 := (div_le_iff₀ (pow_pos hNLeP 8)).mp hEquivPermEqLtTrans
    rw [hOneBound_37, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have h8Impl : (8 : F) ≠ 0 := by
    have hPowEqOnePow : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [hPowEqOnePow]; exact mul_ne_zero (mul_ne_zero hRootNeValuation hRootNeValuation) hRootNeValuation
  obtain ⟨submoduleValuationSubring, arithmeticConstantTuple, matrixZModIdentity, matrixZModEqProd, hInrIdentity_17⟩ :=
    powEqEquivPerm_6 D b hs.eq (powIdentity_582 D b h8Impl hs.eq)
  have haddImpl : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
    intro i j
    rw [show coordinateWronskian D b j i = -coordinateWronskian D b i j by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (coordinateWronskian D b i i) = 0 := by
    intro i; rw [show coordinateWronskian D b i i = 0 by simp only [coordinateWronskian]; ring, map_zero]
  have b0Impl := hb 0
  have b1Impl := hb 1
  have b2Impl := hb 2
  have b3Impl := hb 3
  have eA : coordinateWronskian D b 1 3 = (b 0 / b 3) ^ 7 * coordinateWronskian D b 0 1 + (b 2 / b 3) ^ 7 * coordinateWronskian D b 1 2 := by
    field_simp
    linear_combination -submoduleValuationSubring
  have factorialBoundTransEq : coordinateWronskian D b 1 2 = (b 3 / b 2) ^ 7 * coordinateWronskian D b 1 3 + (b 0 / b 2) ^ 7 * -coordinateWronskian D b 0 1 := by
    field_simp
    linear_combination submoduleValuationSubring
  have eB : coordinateWronskian D b 0 2 = (b 1 / b 0) ^ 7 * coordinateWronskian D b 1 2 + (b 3 / b 0) ^ 7 * coordinateWronskian D b 2 3 := by
    field_simp
    linear_combination arithmeticConstantTuple
  have hPowIdentity_357 : coordinateWronskian D b 1 2 = (b 0 / b 1) ^ 7 * coordinateWronskian D b 0 2 + (b 3 / b 1) ^ 7 * -coordinateWronskian D b 2 3 := by
    field_simp
    linear_combination -arithmeticConstantTuple
  have eCImpl : coordinateWronskian D b 0 3 = (b 1 / b 3) ^ 7 * coordinateWronskian D b 0 1 + (b 2 / b 3) ^ 7 * coordinateWronskian D b 0 2 := by
    field_simp
    linear_combination -matrixZModIdentity
  have eD : coordinateWronskian D b 0 3 = (b 1 / b 0) ^ 7 * coordinateWronskian D b 1 3 + (b 2 / b 0) ^ 7 * coordinateWronskian D b 2 3 := by
    field_simp
    linear_combination matrixZModEqProd
  have pAImpl : w (coordinateWronskian D b 1 3) ≤ max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 1 2)) := eA ▸ haddImpl _ _ _ _ _ _
  have pAImpl_2 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) (w (coordinateWronskian D b 0 1)) := by
    have h := haddImpl 3 2 0 2 (coordinateWronskian D b 1 3) (-coordinateWronskian D b 0 1)
    rwa [Valuation.map_neg, ← factorialBoundTransEq] at h
  have pB : w (coordinateWronskian D b 0 2) ≤ max (w (coordinateWronskian D b 1 2)) (w (coordinateWronskian D b 2 3)) := eB ▸ haddImpl _ _ _ _ _ _
  have hMaxEqBy_32 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 0 2)) (w (coordinateWronskian D b 2 3)) := by
    have h := haddImpl 0 1 3 1 (coordinateWronskian D b 0 2) (-coordinateWronskian D b 2 3)
    rwa [Valuation.map_neg, ← hPowIdentity_357] at h
  have toKInProof : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 0 2)) := eCImpl ▸ haddImpl _ _ _ _ _ _
  have sumInProof : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 1 3)) (w (coordinateWronskian D b 2 3)) := eD ▸ haddImpl _ _ _ _ _ _
  have top : ∀ i j, w (coordinateWronskian D b i j) ≤ max (w (coordinateWronskian D b i j)) (w 2 * E) ∧ (w (coordinateWronskian D b 0 1) ≤
      max (w (coordinateWronskian D b i j)) (w 2 * E)) ∧ w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, h01Impl.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have hPowBound_103 : w (coordinateWronskian D b 1 3) = E := by
    obtain ⟨t1, hPowEqBy_30, hMaxEqBy_13⟩ := top 1 3
    have hMaxEqBy_8 := pAImpl_2.trans (max_le t1 hPowEqBy_30)
    have hMaxLeIdentity_2 := pB.trans (max_le hMaxEqBy_8 hMaxEqBy_13)
    have hSumIdentity_21 := sumInProof.trans (max_le t1 hMaxEqBy_13)
    have rEPred_3 : E ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≤
          max (w (coordinateWronskian D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        mBound_43 (fun i j => w (coordinateWronskian D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) hPowEqBy_30 hMaxLeIdentity_2 hSumIdentity_21 hMaxEqBy_8 t1 hMaxEqBy_13 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp rEPred_3 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have hPowerSeries_5 : w (coordinateWronskian D b 0 2) = E := by
    obtain ⟨t2, hPowEqBy_30, hMaxEqBy_13⟩ := top 0 2
    have hMaxEqBy_8 := hMaxEqBy_32.trans (max_le t2 hMaxEqBy_13)
    have hMaxEqBy_5 := pAImpl.trans (max_le hPowEqBy_30 hMaxEqBy_8)
    have hSumIdentity_21 := toKInProof.trans (max_le hPowEqBy_30 t2)
    have rEPred_3 : E ≤ max (w (coordinateWronskian D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) ≤
          max (w (coordinateWronskian D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        mBound_43 (fun i j => w (coordinateWronskian D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) hPowEqBy_30 t2 hSumIdentity_21 hMaxEqBy_8 hMaxEqBy_5 hMaxEqBy_13 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp rEPred_3 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have hEquivPermEqMapDiv : w (eighthPowerDifference b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact hEquivPermEqLtTrans
  have hEquivPermEqMapDiv_2 : w (eighthPowerDifference b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact hEquivPermEqLtTrans
  have equivRefl : coordinateWronskian D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * coordinateWronskian D b 0 1 +
      eighthPowerDifference b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * coordinateWronskian D b 1 3 := by
    field_simp
    linear_combination hInrIdentity_17
  have hPowIdentity_898 : coordinateWronskian D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * coordinateWronskian D b 2 3 +
      -(eighthPowerDifference b / b 0 ^ 8 * (b 0 / b 3)) * coordinateWronskian D b 1 3 := by
    field_simp
    linear_combination -hInrIdentity_17
  have hMaxEqBy_52 : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 0 1)) (w 4 * E) := by
    rw [equivRefl]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, hPowBound_103]
      exact mul_le_mul_left hEquivPermEqMapDiv _
  have hMaxEqBy_44 : w (coordinateWronskian D b 0 1) ≤ max (w (coordinateWronskian D b 2 3)) (w 4 * E) := by
    rw [hPowIdentity_898]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, hPowBound_103]
      exact mul_le_mul_left hEquivPermEqMapDiv_2 _
  have hq : ∀ i j, w (coordinateWronskian D b i j / b 0 ^ 2) = w (coordinateWronskian D b i j) / maxCoordinateValuation w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (scaledDifferentialMinor D δ b k / b 0 ^ 3) ≤ w 2 * maxWronskianRatio D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * maxWronskianRatio D w b → x ^ 2 ≤ w 4 * maxWronskianRatio D w b ^ 2 := by
    intro x hx
    rw [hOneBound_37, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have hValuationSubringEqMul_2 : w (coordinateWronskian D b 2 3 / b 0 ^ 2) ≤ w 2 * maxWronskianRatio D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact divLeIffZeroLtIffLe (pow_ne_zero 2 hN) h23
  have hPowEqMapPow_8 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have hPowIdentity_121 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have hdec : b 0 * equivPerm_8 D δ b = coordinateWronskian D b 1 3 / b 0 ^ 2 * (coordinateWronskian D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((scaledDifferentialMinor D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (coordinateWronskian D b 1 3 / b 0 ^ 2) ^ 2 * (eighthPowerDifference b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold equivPerm_8
      field_simp
      ring
    have finsuppSingle_53 : w ((scaledDifferentialMinor D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (coordinateWronskian D b 1 3 / b 0 ^ 2) ^ 2 * (eighthPowerDifference b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * maxWronskianRatio D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, hPowEqMapPow_8, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, hPowEqMapPow_8, mul_one, map_mul, map_pow, hq, hPowBound_103, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show maxCoordinateValuation w b * w (equivPerm_8 D δ b) = w (b 0 * equivPerm_8 D δ b) by rw [map_mul, hu], hdec,
      maxIdentity_123 w finsuppSingle_53, map_mul, map_mul, hPowIdentity_121, mul_one, hq, hq, hPowBound_103, hNonnegativeEqMax, hep]
    exact maxIdentity_76 hN hMaxEqBy_52
  · have hmi : scaledDifferentialMinor D δ ![b 0, b 2, b 1, b 3] 2 = scaledDifferentialMinor D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [scaledDifferentialMinor, deletedCoordinateMinor, Function.comp_def, key]
    have hs2Impl : equivPerm_8 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * scaledDifferentialMinor D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        coordinateWronskian D b 2 3 * (b 1 ^ 8 * b 3 * coordinateWronskian D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * coordinateWronskian D b 2 3)) /
        b 1 ^ 14 := rfl
    have hdec : b 0 * equivPerm_8 D δ ![b 0, b 2, b 1, b 3] = coordinateWronskian D b 0 2 / b 0 ^ 2 *
        (coordinateWronskian D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((scaledDifferentialMinor D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [hs2Impl, hmi]
      field_simp
      ring
    have finsuppSingle_53 : w ((scaledDifferentialMinor D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * maxWronskianRatio D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, hPowEqMapPow_8, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have honeImpl : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (hPowEqMapPow_8 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (coordinateWronskian D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right honeImpl _
          _ ≤ w 4 * maxWronskianRatio D w b ^ 2 := by rw [mul_one]; exact hsq _ hValuationSubringEqMul_2
    rw [show maxCoordinateValuation w b * w (equivPerm_8 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * equivPerm_8 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], hdec,
      maxIdentity_123 w finsuppSingle_53, map_mul, map_mul, hPowIdentity_121, mul_one, hq, hq, hPowerSeries_5, hNonnegativeEqMax, hep,
      max_comm (w (coordinateWronskian D b 0 1))]
    exact maxIdentity_76 hN hMaxEqBy_44

def detFinThree_8 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem iIdentity_19 (k i : Fin 4) : detFinThree_8 k (detFinThree_8 k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def equivPerm_53 (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨detFinThree_8 k, detFinThree_8 k, iIdentity_19 k, iIdentity_19 k⟩

theorem finCasesGt_5 {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    equivPermLam k b = fun i => b (detFinThree_8 k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem kIdentity_17 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem univIdentityEquivPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation w (equivPermLam k b) = maxCoordinateValuation w b := by
  rw [finCasesGt_5]
  exact univIdentity_91 (equivPerm_53 k) (fun i => w (b i))

theorem unfoldUnivIdentityEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : maxWronskianRatio D w (equivPermLam k b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [univIdentityEquivPermEq, finCasesGt_5]
  congr 1
  exact univIdentity_91 (Equiv.prodCongr (equivPerm_53 k) (equivPerm_53 k))
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))

theorem valuationMapNegEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D b i j) = w (coordinateWronskian D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold coordinateWronskian
  ring

theorem nonnegativeIdentity_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : pairedWronskianRatio D w (equivPermLam k b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio
  rw [univIdentityEquivPermEq]
  rcases kIdentity_17 k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (coordinateWronskian D b 1 0)) (w (coordinateWronskian D b 3 2)) / maxCoordinateValuation w b ^ 2 = _
    rw [valuationMapNegEq_8 D w b 1 0, valuationMapNegEq_8 D w b 3 2]
  · show max (w (coordinateWronskian D b 2 3)) (w (coordinateWronskian D b 0 1)) / maxCoordinateValuation w b ^ 2 = _
    rw [max_comm]
  · show max (w (coordinateWronskian D b 3 2)) (w (coordinateWronskian D b 1 0)) / maxCoordinateValuation w b ^ 2 = _
    rw [valuationMapNegEq_8 D w b 3 2, valuationMapNegEq_8 D w b 1 0, max_comm]

theorem equivPermIdentity_38 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (eighthPowerDifference (equivPermLam k b)) = w (eighthPowerDifference b) := by
  rcases kIdentity_17 k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem unfoldEqInProof_57 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    eighthPowerGapRatio w (equivPermLam k b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio
  rw [equivPermIdentity_38 w b heq, univIdentityEquivPermEq]

def detFinThree_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem matrixDetFinThreeEq_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 0 = detFinThree_12 D a c 1 2 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixDetFinThreeEq_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 1 = detFinThree_12 D a c 0 2 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixDetFinThreeEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 2 = detFinThree_12 D a c 0 1 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixDetFinThreeEq_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : deletedCoordinateMinor D a c 3 = detFinThree_12 D a c 0 1 2 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]; rfl

theorem matrixConsValEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (scaledDifferentialMinor D δ (equivPermLam k b) j) = w (scaledDifferentialMinor D δ b (detFinThree_8 k j)) := by
  rcases kIdentity_17 k with rfl | rfl | rfl | rfl <;>
  rcases kIdentity_17 j with rfl | rfl | rfl | rfl <;>
  simp only [detFinThree_8, Matrix.cons_val] <;>
  simp only [scaledDifferentialMinor, matrixDetFinThreeEq_10, matrixDetFinThreeEq_9, matrixDetFinThreeEq_6, matrixDetFinThreeEq_8] <;>
  simp only [detFinThree_12, equivPermLam, existsFrameFlat, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem unfoldUnivIdentityEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    maxScaledMinorRatio D w δ (equivPermLam k b) = maxScaledMinorRatio D w δ b := by
  have e : scaledMinorValuationRatio D w δ (equivPermLam k b) = fun j => scaledMinorValuationRatio D w δ b (detFinThree_8 k j) := by
    funext j
    unfold scaledMinorValuationRatio
    rw [matrixConsValEq, univIdentityEquivPermEq]
  unfold maxScaledMinorRatio
  rw [e]
  exact univIdentity_91 (equivPerm_53 k) (scaledMinorValuationRatio D w δ b)

theorem powBoundOneBound_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (k : Fin 4) : SubMatrixRelEqCases D (equivPermLam k b) := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases kIdentity_17 k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [finCasesGt_5]
    exact hNeInProof _
  · rcases kIdentity_17 k with rfl | rfl | rfl | rfl
    · exact ⟨oneMemPow, powBoundInProof, oneBound⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm oneMemPow, fun h => powBoundInProof (by linear_combination heq + h),
        fun h => oneBound (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq + h), Ne.symm powBoundInProof,
        fun h => oneBound (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => oneMemPow (by linear_combination heq - h),
        fun h => powBoundInProof (by linear_combination heq - h), fun h => oneBound (by linear_combination h)⟩
  · rw [finCasesGt_5]
    exact algebraMapInProof_147 _ _ fun h => hij ((equivPerm_53 k).injective h)

theorem nonnegativeIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : NonnegativeCondition D w δ b) (k : Fin 4) :
    NonnegativeCondition D w δ (equivPermLam k b) ∧ maxCoordinateValuation w (equivPermLam k b) = maxCoordinateValuation w b ∧
      maxWronskianRatio D w (equivPermLam k b) = maxWronskianRatio D w b ∧ pairedWronskianRatio D w (equivPermLam k b) = pairedWronskianRatio D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := univIdentityEquivPermEq w b k
  have hep := unfoldUnivIdentityEq_6 D w b k
  have hN := nonnegativeIdentity_17 D w b k
  refine ⟨⟨powBoundOneBound_12 D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, finCasesGt_5]
    exact hu _
  · rw [unfoldEqInProof_57 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [unfoldUnivIdentityEq_5, hep]
    exact hjm

theorem powIdentity_1150 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * scaledDifferentialMinor D δ b 0 = b 0 ^ 7 * scaledDifferentialMinor D δ b 2 - 4 * E * coordinateWronskian D b 1 3 ∧
      -((-b 2 ^ 7) * scaledDifferentialMinor D δ b 1) = (-b 1 ^ 7) * scaledDifferentialMinor D δ b 2 + 4 * E * coordinateWronskian D b 0 3 ∧
      -((-b 2 ^ 7) * scaledDifferentialMinor D δ b 3) = b 3 ^ 7 * scaledDifferentialMinor D δ b 2 - 4 * E * coordinateWronskian D b 0 1 := by
  subst hE
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem mulBoundInProof_392 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem inlInrLeSupEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (hem : firstPairValuationRatio w b < 1) :
    w (b 2) = maxCoordinateValuation w b := by
  have inlInr : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h01Impl : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
    unfold firstPairValuationRatio at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr inlInr)] at hem
  by_contra h2
  have h2' : w (b 2) < maxCoordinateValuation w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : maxCoordinateValuation w b = w (b i) := hi
  have h3 : w (b 3) = maxCoordinateValuation w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : maxCoordinateValuation w b ≤ _) (not_le.mpr h01Impl)
    · exact absurd (hi' ▸ le_max_right _ _ : maxCoordinateValuation w b ≤ _) (not_le.mpr h01Impl)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < maxCoordinateValuation w b → w (b j ^ 8) < maxCoordinateValuation w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < maxCoordinateValuation w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) h01Impl)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) h01Impl)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem equivPermLePow_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    w (eighthPowerDifference b) ≤ w 4 * maxCoordinateValuation w b ^ 8 := by
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hs.atTopAlgebraMap 0 1 (by decide)
  have inlInr : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hM0Impl : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b (hs.ne 0)
  have hT0Impl : maxWronskianRatio D w b ≠ 0 := valueNeZero_425 D w b (hs.ne 0) hp
  have hM1 : firstPairValuationRatio w b ≤ 1 := oneBound_324 w b
  have hpos : weightedWronskianRatio D w b ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) algebraMapInProof_156
  have hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have hNbNonneg : eighthPowerGapRatio w b ≠ 0 := ne_zero_of_lt hc
    unfold weightedWronskianRatio at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hM0Impl) hNbNonneg)
    rw [div_le_iff₀ hd] at hpos
    have e1 : maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b ^ 2 = eighthPowerGapRatio w b * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 * (firstPairValuationRatio w b ^ 4 * eighthPowerGapRatio w b) =
        (w 4 * firstPairValuationRatio w b ^ 8) * (maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show firstPairValuationRatio w b ^ 8 = firstPairValuationRatio w b ^ 4 * firstPairValuationRatio w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hT0Impl) hNbNonneg)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have hSpanGtDerivation : eighthPowerGapRatio w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold eighthPowerGapRatio at hSpanGtDerivation
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr))] at hSpanGtDerivation

theorem powBoundInProof_1180 {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m prodEqMul u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (hvImpl : w v ≤ N ^ 7) (hm2Impl : w prodEqMul ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * prodEqMul)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w prodEqMul ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' hvImpl hm2Impl
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem charZeroCharZeroOfInjectiveAlgebraLe_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hem : firstPairValuationRatio w b < 1) (hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hmn : scaledMinorValuationRatio D w δ b 2 ≤ firstPairValuationRatio w b * maxWronskianRatio D w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    maxScaledMinorRatio D w δ b ≤ maxWronskianRatio D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have inlInr : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hPowBound_4 : 0 < maxCoordinateValuation w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 inlInr)
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = maxCoordinateValuation w b := inlInrLeSupEq w b hs hem
  have hbe := equivPermLePow_3 w δ b hs algebraMapInProof_156
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have h8Impl : w 4 * (maxCoordinateValuation w b ^ 4) ^ 2 = w 4 * maxCoordinateValuation w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 :=
    mulBoundInProof_392 w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [h8Impl, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = eighthPowerDifference b by
        unfold eighthPowerDifference; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 :=
    mulBoundInProof_392 w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [h8Impl, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = eighthPowerDifference b by
        unfold eighthPowerDifference; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hQ2Impl : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr hw2Impl)]
    calc _ ≤ (w 2 * maxCoordinateValuation w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * maxCoordinateValuation w b ^ 8 * w 2 := by
        rw [show maxCoordinateValuation w b ^ 8 = (maxCoordinateValuation w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have arithmeticAllDegreesForm := (hR K F w δ h2 hap).1 b hs.eq
  have hMulEqBy_166 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le arithmeticAllDegreesForm hQ2Impl)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, c3Impl⟩ := powIdentity_1150 D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (coordinateWronskian D b k l) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]; exact this
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (oneBound_324 w b))
    unfold scaledMinorValuationRatio at this; rwa [div_le_iff₀ hPowBound_4] at this
  have hu : w (-b 2 ^ 7) = maxCoordinateValuation w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have hvImpl : ∀ i, w (b i ^ 7) ≤ maxCoordinateValuation w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have pairIdentity : w (scaledDifferentialMinor D δ b 0) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 :=
    powBoundInProof_1180 w _ _ _ _ _ _ _ _ inlInr h2 hu (hvImpl 0) hm2Impl hMulEqBy_166 (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (scaledDifferentialMinor D δ b 1) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 :=
    powBoundInProof_1180 w _ _ _ _ _ _ _ _ inlInr h2 hu (by rw [Valuation.map_neg]; exact hvImpl 1) hm2Impl
      hMulEqBy_166 (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaledDifferentialMinor D δ b 1), c1]
                                exact Valuation.map_add w _ _)
  have f3Impl : w (scaledDifferentialMinor D δ b 3) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 :=
    powBoundInProof_1180 w _ _ _ _ _ _ _ _ inlInr h2 hu (hvImpl 3) hm2Impl hMulEqBy_166 (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * scaledDifferentialMinor D δ b 3), c3Impl]; exact Valuation.map_sub w _ _)
  have hmjImpl : ∀ j, scaledMinorValuationRatio D w δ b j ≤ maxWronskianRatio D w b := by
    intro j
    have hj : w (scaledDifferentialMinor D δ b j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
      fin_cases j
      · exact pairIdentity
      · exact f1
      · exact hm2Impl
      · exact f3Impl
    unfold scaledMinorValuationRatio; rw [div_le_iff₀ hPowBound_4]; exact hj
  exact Finset.sup_le fun j _ => hmjImpl j

theorem maxIdentity_191 {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem maxIdentity_90 (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem mulLtC {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem xLeY_16 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem maxBound_73 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine xLeY_16 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem valuationMapNegEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := by
  have e : coordinateWronskian D b j i = -coordinateWronskian D b i j := by simp only [coordinateWronskian]; ring
  rw [e, Valuation.map_neg]

theorem maxIdentity_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (scaledDifferentialMinor D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (eighthPowerDifference a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (coordinateWronskian D a 1 3) = P * N ^ 2) :
    max (w (equivPerm_8 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (coordinateWronskian D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (equivPerm_8 D δ a) * N ^ 14 = w (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)) := by
    rw [equivPerm_8, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3) =
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1) +
        (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3 ^ 2) := by ring
  have hmainImpl : w (coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1)) =
      w (coordinateWronskian D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have hPowEqPowLePowRightOfLeOne : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have hLogEqBy_7 : w (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (scaledDifferentialMinor D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right hPowEqPowLePowRightOfLeOne _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have hLogEqBy_17 : w (eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (eighthPowerDifference a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right hPowEqPowLePowRightOfLeOne _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, maxIdentity_191 w _ _ ((w.map_add _ _).trans (max_le hLogEqBy_7 hLogEqBy_17)),
    hmainImpl]

theorem maxIdentity_164 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hem : firstPairValuationRatio w b < 1) (hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hmn : scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b) (hjm : maxScaledMinorRatio D w δ b ≤ maxWronskianRatio D w b)
    (hnn : pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b) (hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8)
    (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b) :
    max (max (maxCoordinateValuation w b * w (equivPerm_8 D δ b)) (maxCoordinateValuation w b * w (equivPerm_8 D δ (equivPermLam 1 b))))
        (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) =
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hb0Impl : b 0 ≠ 0 := hs.ne 0
  have hN : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b hb0Impl
  have hE0 : firstPairValuationRatio w b ≠ 0 := valueNeZero_678 w b hb0Impl
  have hOneBound_37 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = firstPairValuationRatio w b * maxCoordinateValuation w b := by
    rw [firstPairValuationRatio, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) =
      maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hSubNeSubNeZero : max (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3)) = pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    rw [pairedWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hPowIdentity_919 : ∀ k, w (scaledDifferentialMinor D δ b k) = scaledMinorValuationRatio D w δ b k * maxCoordinateValuation w b ^ 3 := fun k => by
    rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hEquivPermEqLtTrans : w (eighthPowerDifference b) = eighthPowerGapRatio w b * maxCoordinateValuation w b ^ 8 := by
    rw [eighthPowerGapRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hDetFinThree_16 : ∀ k, scaledMinorValuationRatio D w δ b k ≤ maxWronskianRatio D w b := fun k =>
    (Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have hPowEqPowLePowRight_27 : ∀ x, maxCoordinateValuation w b * x * maxCoordinateValuation w b ^ 13 = x * maxCoordinateValuation w b ^ 14 := fun x => by
    rw [show maxCoordinateValuation w b ^ 14 = maxCoordinateValuation w b ^ 13 * maxCoordinateValuation w b from pow_succ _ _]; ac_rfl
  have polynomialEqMvPolynomial : w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 * maxCoordinateValuation w b ^ 13 =
      w 2 * w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b ^ 2 * maxCoordinateValuation w b ^ 13 := by
    rw [hOneBound_37, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have equivPermLam_2 : pairedWronskianRatio D w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 13 =
      max (w (coordinateWronskian D b 0 1) * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11) (w (coordinateWronskian D b 2 3) * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11) := by
    rw [show maxCoordinateValuation w b ^ 13 = maxCoordinateValuation w b ^ 2 * maxCoordinateValuation w b ^ 11 by rw [← pow_add],
      show pairedWronskianRatio D w b * maxWronskianRatio D w b * (maxCoordinateValuation w b ^ 2 * maxCoordinateValuation w b ^ 11) =
        pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11 by ac_rfl,
      ← hSubNeSubNeZero, maxIdentity_90, maxIdentity_90]
  rw [maxIdentity_90, maxIdentity_90, maxIdentity_90, hPowEqPowLePowRight_27, hPowEqPowLePowRight_27, polynomialEqMvPolynomial, equivPermLam_2]
  clear hPowEqPowLePowRight_27 polynomialEqMvPolynomial equivPermLam_2 algebraMapInProof_156 hpn
  generalize maxCoordinateValuation w b = N at *
  generalize firstPairValuationRatio w b = E at *
  generalize maxWronskianRatio D w b = P at *
  have hE : E ≤ 1 := hem.le
  have primesInProof_23 : E * N ≠ 0 := mul_ne_zero hE0 hN
  have equivPerm := valuationMapNegEq_2 D w b
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have hPowEqPowLePowLeft_12 : w (scaledDifferentialMinor D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [hPowIdentity_919]; exact mul_le_mul_left hmn _
  have hPowIdentity_966 : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [hPowIdentity_919]; exact mul_le_mul_left (hDetFinThree_16 k) _
  have hPowBound_94 : w (coordinateWronskian D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (hSubNeSubNeZero.le.trans (mul_le_mul_left hnn _))
  have hPowBound_93 : w (coordinateWronskian D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (hSubNeSubNeZero.le.trans (mul_le_mul_left hnn _))
  have hbe : w (eighthPowerDifference b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [hEquivPermEqLtTrans, ← hOneBound_37]; exact mul_le_mul_left hnb _
  have hlt : w (eighthPowerDifference b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact mulLtC (mul_lt_one' h2 h2) (pow_ne_zero 8 primesInProof_23)
  have hbbImpl : w (b 0) = w (b 1) := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with l | l
    · have e : w (eighthPowerDifference b) = w (b 1) ^ 8 := by
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (eighthPowerDifference b) = w (b 0) ^ 8 := by
        rw [eighthPowerDifference, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have hValuationIdentity_52 : w (b 0) = E * N := by rw [← hm, ← hbbImpl, max_self]
  have hMulIdentity_520 : w (b 1) = E * N := by rw [← hbbImpl, hValuationIdentity_52]
  have hT0Impl : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
      (le_antisymm ((hplImpl 0 1).trans h0.le) zero_le)
  have cardInProof_130 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := mulLtC (mul_lt_one_of_lt_of_le h2 hE) hT0Impl
    simpa only [mul_assoc] using this
  have hE2Impl : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have hLtOfLtOfLeIdentity_7 : N * w (coordinateWronskian D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right hPowBound_94 N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have hPowEqPowLePowRight_72 : E * N * w (coordinateWronskian D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (coordinateWronskian D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (hPowBound_93.trans hE2Impl) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have hDetFinThree_25 : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have hDetFinThree_28 : w (b 3) ≠ 0 := by rw [coeffInProof_53]; exact hN
  have hDetFinThree_35 : w (b 1) ≠ 0 := by rw [hMulIdentity_520]; exact primesInProof_23
  have hDetFinThree_13 : w (b 0) ≠ 0 := by rw [hValuationIdentity_52]; exact primesInProof_23
  have h12 : w (coordinateWronskian D b 1 2) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    maxBound_73 w hDetFinThree_28 (q := b 2) (r := b 1) (Y := coordinateWronskian D b 1 3) (Z := coordinateWronskian D b 3 2)
      (by simp only [coordinateWronskian]; ring) (by rw [hb2, coeffInProof_53]) (by rw [hMulIdentity_520, coeffInProof_53, equivPerm]; exact hPowEqPowLePowRight_72)
  have hAddSubgroupBound : w (coordinateWronskian D b 0 2) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (maxBound_73 w hDetFinThree_35 (q := b 2) (r := b 0) (Y := coordinateWronskian D b 0 1)
      (Z := coordinateWronskian D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [coordinateWronskian]; ring)
      (by rw [hb2, hMulIdentity_520]; exact hLtOfLtOfLeIdentity_7)
      (by rw [hValuationIdentity_52, hMulIdentity_520]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (maxBound_73 w hDetFinThree_35 (q := b 3) (r := b 0) (Y := coordinateWronskian D b 0 1)
      (Z := coordinateWronskian D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (coordinateWronskian D b 1 3))
      (by simp only [coordinateWronskian]; ring) (by rw [coeffInProof_53, hMulIdentity_520]; exact hLtOfLtOfLeIdentity_7)
      (by rw [hValuationIdentity_52, hMulIdentity_520])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (hPowBound_94.trans hE2Impl)
  have h23 : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (hPowBound_93.trans hE2Impl)
  have h13 : w (coordinateWronskian D b 1 3) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (coordinateWronskian D b i i) = 0 := fun i => by simp [coordinateWronskian]
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound
      | (rw [equivPerm]; first | exact h01Impl | exact h23 | exact h13 | exact hAddNeZero_2 | exact h12 | exact hAddSubgroupBound)
      | (rw [hdiag]; exact zero_le)
  have hTleImpl : P * N ^ 2 ≤ max (w (coordinateWronskian D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => hallImpl q.1 q.2
  have hPowIdentity_578 : w (coordinateWronskian D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (hplImpl 1 3) ?_
    rcases le_max_iff.mp hTleImpl with h | h
    · exact h
    · exact absurd (cardInProof_130.trans_le h) (lt_irrefl _)
  have subgroupEquiv_8 : w (coordinateWronskian D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (coordinateWronskian D b 0 2)) :=
    maxBound_73 w hDetFinThree_13 (q := b 2) (r := b 1) (Y := coordinateWronskian D b 1 0) (Z := coordinateWronskian D b 0 2)
      (by simp only [coordinateWronskian]; ring) (by rw [hb2, hValuationIdentity_52, equivPerm]; exact hLtOfLtOfLeIdentity_7) (by rw [hMulIdentity_520, hValuationIdentity_52])
  have subalgebraSubmoduleMatrix : w (coordinateWronskian D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (coordinateWronskian D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    maxBound_73 w hDetFinThree_25 (q := b 3) (r := b 1) (Y := coordinateWronskian D b 1 2) (Z := coordinateWronskian D b 2 3)
      (by simp only [coordinateWronskian]; ring) (by rw [coeffInProof_53, hb2]; exact mul_le_mul_right subgroupEquiv_8 _)
      (by rw [hMulIdentity_520, hb2]; exact hPowEqPowLePowRight_72)
  have hPowIdentity_353 : w (coordinateWronskian D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (hplImpl 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (coordinateWronskian D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← hPowIdentity_578]
      exact subalgebraSubmoduleMatrix.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (cardInProof_130.trans_le h) (lt_irrefl _)
  have hmid : coordinateWronskian D b 1 3 * scaledDifferentialMinor D δ b 3 = coordinateWronskian D b 1 0 * scaledDifferentialMinor D δ b 0 + coordinateWronskian D b 1 2 * scaledDifferentialMinor D δ b 2 := by
    simp only [coordinateWronskian, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have hPowEqBy_259 : w (scaledDifferentialMinor D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (coordinateWronskian D b 1 0) * w (scaledDifferentialMinor D δ b 0) ≤ w (coordinateWronskian D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [equivPerm, hPowIdentity_578]
      calc w (coordinateWronskian D b 0 1) * w (scaledDifferentialMinor D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' hPowBound_94 (hPowIdentity_966 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (coordinateWronskian D b 1 2) * w (scaledDifferentialMinor D δ b 2) ≤ w (coordinateWronskian D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [hPowIdentity_578]; exact mul_le_mul' (hplImpl 1 2) hPowEqPowLePowLeft_12
    have := maxBound_73 w (by rw [hPowIdentity_578]; exact hT0Impl) hmid hq hr
    rwa [max_self] at this
  have hkmi : scaledDifferentialMinor D δ (equivPermLam 1 b) 2 = -scaledDifferentialMinor D δ b 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have hEquivPermIdentity_13 : eighthPowerDifference (equivPermLam 1 b) = -eighthPowerDifference b := by
    simp only [eighthPowerDifference]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have hDetFinThree_22 : coordinateWronskian D (equivPermLam 1 b) 1 3 = coordinateWronskian D b 0 2 := by simp only [coordinateWronskian]; rfl
  have hDetFinThree_37 : coordinateWronskian D (equivPermLam 1 b) 0 1 = coordinateWronskian D b 1 0 := by simp only [coordinateWronskian]; rfl
  have hA := maxIdentity_136 D w δ b hN hE hb2 coeffInProof_53 hValuationIdentity_52.le hPowEqPowLePowLeft_12 hbe hPowIdentity_578
  have hB := maxIdentity_136 D w δ (equivPermLam 1 b) hN hE (coeffInProof_53 : w (equivPermLam 1 b 2) = N)
    (hb2 : w (equivPermLam 1 b 3) = N) (hMulIdentity_520.le : w (equivPermLam 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact hPowEqBy_259) (by rw [hEquivPermIdentity_13, Valuation.map_neg]; exact hbe)
    (by rw [hDetFinThree_22]; exact hPowIdentity_353)
  rw [hDetFinThree_37, equivPerm] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h8Impl := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at h8Impl
    have hPowEqPowLePowRight_105 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hPowEqPowLePowRight_105
    linear_combination h8Impl
  have hidImpl : b 2 ^ 8 * b 0 * b 1 * coordinateWronskian D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * coordinateWronskian D b 0 1 + eighthPowerDifference b * b 0 * b 2 * coordinateWronskian D b 1 3 := by
    simp only [eighthPowerDifference, coordinateWronskian]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (coordinateWronskian D b 2 3) ≤ max (w (coordinateWronskian D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, hValuationIdentity_52, hMulIdentity_520]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) primesInProof_23) primesInProof_23
    refine maxBound_73 w hpz hidImpl ?_ ?_
    · simp only [map_mul, map_pow]
      rw [hValuationIdentity_52, hMulIdentity_520, hb2, coeffInProof_53]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [hValuationIdentity_52, hb2, hMulIdentity_520, hPowIdentity_578]
      calc w (eighthPowerDifference b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have hZImpl : w (coordinateWronskian D b 2 3) * P * N ^ 11 ≤
      max (w (coordinateWronskian D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [maxIdentity_90, maxIdentity_90]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) hZImpl) (le_max_right _ _)

theorem addLeZ {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem mulBoundInProof_345 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have h2InProof_4 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w h2InProof_4
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem powLeY_2 {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem xLeY_26 {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem leSupMemUnivLt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb0Impl : b 0 ≠ 0) (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b hb0Impl
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem powBoundInProof_1852 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D b)
    (hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b) (hmn : scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8) (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) :
    w (scaledDifferentialMinor D δ b 3) ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < maxCoordinateValuation w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hUnfoldIdentity_7 := oneBound_324 w b
  have memComplSingletonIff : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (eighthPowerDifference b) ≤ w 4 * maxCoordinateValuation w b ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' hUnfoldIdentity_7 8)
  have hplImpl : w (coordinateWronskian D b 0 1) ≤ firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    have h := hpn.le
    unfold firstWronskianRatio at h
    exact (div_le_iff₀ (hp 2)).mp h
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    have h := hmn
    unfold scaledMinorValuationRatio at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have hidImpl : b 2 ^ 7 * scaledDifferentialMinor D δ b 3 = b 3 ^ 7 * scaledDifferentialMinor D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        coordinateWronskian D b 0 1 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ maxCoordinateValuation w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hPowEqPowMul_10 : w 4 * maxCoordinateValuation w b ^ 8 = w 4 * (maxCoordinateValuation w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    refine mulBoundInProof_345 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = eighthPowerDifference b := by
      unfold eighthPowerDifference; ring
    rw [e, ← hPowEqPowMul_10]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    refine mulBoundInProof_345 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -eighthPowerDifference b := by
      unfold eighthPowerDifference; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← hPowEqPowMul_10]; exact hbe
  have hSBound_4 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * maxCoordinateValuation w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact addLeZ w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr memComplSingletonIff)]
    calc _ ≤ (w 2 * maxCoordinateValuation w b ^ 4) ^ 2 := pow_le_pow_left' hSBound_4 2
      _ = w 2 * maxCoordinateValuation w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hCountablePolynomialIdentity : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * maxCoordinateValuation w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have hPowEqMapPow_7 : w (b 2 ^ 7) = maxCoordinateValuation w b ^ 7 := by rw [map_pow, hb2]
  apply xLeY_26 (pow_ne_zero 7 hA)
  rw [← hPowEqMapPow_7, ← map_mul, hidImpl]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, coeffInProof_53, hPowEqMapPow_7]
    exact mul_le_mul' le_rfl hm2Impl
  · rw [map_mul, hPowEqMapPow_7]
    calc _ ≤ w 2 * maxCoordinateValuation w b ^ 8 * (firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) := mul_le_mul' hCountablePolynomialIdentity hplImpl
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem equivPermLeMax_6 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (hs : SubMatrixRelEqCases D b)
    (hem : firstPairValuationRatio w b < 1) (hpn : firstWronskianRatio D w b < firstPairValuationRatio w b * maxWronskianRatio D w b)
    (hmn : scaledMinorValuationRatio D w δ b 2 ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b) (hjm : maxScaledMinorRatio D w δ b ≤ maxWronskianRatio D w b)
    (hnn : pairedWronskianRatio D w b ≤ w 2 * firstPairValuationRatio w b ^ 2 * maxWronskianRatio D w b) (hnb : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8)
    (hb2 : w (b 2) = maxCoordinateValuation w b) (coeffInProof_53 : w (b 3) = maxCoordinateValuation w b) (algebraMapInProof_156 : DisjointSubgroupEquivCondition D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (equivPermLam k b (Fin.castSucc c)) = maxCoordinateValuation w b) :
    maxCoordinateValuation w b * w (equivPerm_38 D δ (equivPermLam k b) c) ≤
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) := by
  have hA : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < maxCoordinateValuation w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hMBound := powBoundInProof_1852 hR D w δ b h2 hap hs hpn hmn hnb hb2 coeffInProof_53
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    have h := hmn
    unfold scaledMinorValuationRatio at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold maxWronskianRatio
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have hNonnegativeEqUnfold : w (coordinateWronskian D b 0 1) ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    unfold pairedWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have hNonnegativeEqBy_7 : w (coordinateWronskian D b 1 0) ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    have e : coordinateWronskian D b 1 0 = -coordinateWronskian D b 0 1 := by unfold coordinateWronskian; ring
    rw [e, Valuation.map_neg]; exact hNonnegativeEqUnfold
  have coefficientNormInProof : ∀ x : F, w x ≤ w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 →
      w (x ^ 2) ≤ max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * firstPairValuationRatio w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2 * maxCoordinateValuation w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have hT2Impl : ∀ u v p q : F, w u ≤ maxCoordinateValuation w b → w v ≤ maxCoordinateValuation w b → w p ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 →
      w q ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 → w (u * v * p * q) ≤
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 6 := by
    intro u v p q hu hvImpl hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ maxCoordinateValuation w b * maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) * (pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu hvImpl) hp') hq
      _ = pairedWronskianRatio D w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have coefficientNormMvPolynomial : ∀ s u p : F, w s ≤ maxCoordinateValuation w b ^ 8 → w u ≤ maxCoordinateValuation w b → w p ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 →
      w (s * u * p) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ maxCoordinateValuation w b ^ 8 * maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hPowIdentity_52 : ∀ i, w (b i ^ 8) ≤ maxCoordinateValuation w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have hPowEqOneLePow_8 : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ maxCoordinateValuation w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (hPowIdentity_52 i) (hPowIdentity_52 j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = maxCoordinateValuation w b → w (x ^ 2) ≤
      max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 6 →
      w q ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 → w t ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) * maxCoordinateValuation w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine addLeZ w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ maxCoordinateValuation w b ^ 7 * (max (pairedWronskianRatio D w b * maxWronskianRatio D w b) (w 4 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) *
            maxCoordinateValuation w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ pairedWronskianRatio D w b * maxCoordinateValuation w b ^ 2 * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 11) := mul_le_mul' hq ht
        _ = pairedWronskianRatio D w b * maxWronskianRatio D w b * maxCoordinateValuation w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨analyticAtInProof, l1⟩ := leSupMemUnivLt w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : equivPerm_38 D δ (equivPermLam 2 b) 0 =
        (scaledDifferentialMinor D δ b 2 ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) / b 2 ^ 7 := by
      simp only [equivPerm_38, equivPermLam, existsFrameFlat, equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact powLeY_2 6 hA (addLeZ w (coefficientNormInProof _ hm2Impl)
      (hT2Impl _ _ _ _ (hle 3) (hle 0) (hpe 3 1) hNonnegativeEqUnfold))
  · have e : equivPerm_38 D δ (equivPermLam 2 b) 1 =
        (b 2 ^ 7 * scaledDifferentialMinor D δ b 3 ^ 2 + coordinateWronskian D b 0 1 * (b 3 ^ 8 * b 1 * coordinateWronskian D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * coordinateWronskian D b 0 1)) / b 3 ^ 14 := by
      simp only [equivPerm_38, equivPermLam, existsFrameFlat, equivPerm_8, eighthPowerDifference, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, coeffInProof_53]
    exact powLeY_2 13 hA (hB _ _ _ 2 hb2 (coefficientNormInProof _ hMBound) hNonnegativeEqUnfold
      (addLeZ w (coefficientNormMvPolynomial _ _ _ (hPowIdentity_52 3) (hle 1) (hpe 2 0))
        (coefficientNormMvPolynomial _ _ _ (hPowEqOneLePow_8 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [equivPermLam, existsFrameFlat] at h
    exact absurd h (ne_of_lt analyticAtInProof)
  · have e : equivPerm_38 D δ (equivPermLam 3 b) 0 =
        (scaledDifferentialMinor D δ b 3 ^ 2 + b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) / b 3 ^ 7 := by
      simp only [equivPerm_38, equivPermLam, equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, coeffInProof_53]
    exact powLeY_2 6 hA (addLeZ w (coefficientNormInProof _ hMBound)
      (hT2Impl _ _ _ _ (hle 2) (hle 1) (hpe 2 0) hNonnegativeEqBy_7))
  · have e : equivPerm_38 D δ (equivPermLam 3 b) 1 =
        (b 3 ^ 7 * scaledDifferentialMinor D δ b 2 ^ 2 + coordinateWronskian D b 1 0 * (b 2 ^ 8 * b 0 * coordinateWronskian D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * coordinateWronskian D b 1 0)) / b 2 ^ 14 := by
      simp only [equivPerm_38, equivPermLam, equivPerm_8, eighthPowerDifference, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact powLeY_2 13 hA (hB _ _ _ 3 coeffInProof_53 (coefficientNormInProof _ hm2Impl) hNonnegativeEqBy_7
      (addLeZ w (coefficientNormMvPolynomial _ _ _ (hPowIdentity_52 2) (hle 0) (hpe 3 1))
        (coefficientNormMvPolynomial _ _ _ (hPowEqOneLePow_8 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [equivPermLam] at h
    exact absurd h (ne_of_lt l1)

def equivPerm_55 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def equivPerm_42 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem finCasesEquivPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : maxCoordinateValuation w (equivPermLam k b) = maxCoordinateValuation w b := by
  fin_cases k
  · rfl
  · show maxCoordinateValuation w (equivPermLam 1 b) = maxCoordinateValuation w b
    have e : equivPermLam 1 b = fun i => b (equivPerm_55 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact univIdentity_91 equivPerm_55 (fun i => w (b i))
  · show maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b
    exact univIdentityEquivPermEq_2 w b
  · show maxCoordinateValuation w (equivPermLam 3 b) = maxCoordinateValuation w b
    have e : equivPermLam 3 b = fun i => b (equivPerm_42 i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact univIdentity_91 equivPerm_42 (fun i => w (b i))

theorem equivPermIdentity_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : equivPerm_38 D δ b 0 = equivPerm_6 D δ b :=
  rfl

theorem equivPermIdentity_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    equivPerm_38 D δ b 1 = equivPerm_8 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem equivPermIdentity_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : equivPerm_38 D δ b 2 = equivPerm_8 D δ b :=
  rfl

theorem cIdentity_39 : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem powStrictBound_148 {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem castSuccEqDerivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = maxCoordinateValuation w b ∧
      derivativeInProof_2 D w δ b = maxCoordinateValuation w b * w (equivPerm_38 D δ b c) := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = maxCoordinateValuation w b
  · exact ⟨0, h0, by rw [derivativeInProof_2, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = maxCoordinateValuation w b
  · exact ⟨2, h2, by rw [derivativeInProof_2, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [derivativeInProof_2, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = maxCoordinateValuation w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have analyticAtInProof := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have l2Impl := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = maxCoordinateValuation w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < maxCoordinateValuation w b → w (b j ^ 8) < maxCoordinateValuation w b ^ 8 := fun j hj => by
    rw [map_pow]; exact powStrictBound_148 hj
  have : w (b 3 ^ 8) < maxCoordinateValuation w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 l2Impl))) (hlt 0 analyticAtInProof))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem primrecSuccValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = maxCoordinateValuation (S.w d) b) : S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound b := by
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun j _ => S.hPrimrecSuccEqZero _
  have n1 : S.finsuppStrictBound (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have n2Impl : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := valueNeZero_605 S.finsuppStrictBound b (hb 0)
  refine aEqB_16 n1 n2Impl ?_ (by rw [S.hPrimrecSuccEqZero, hA])
  rw [← S.size d, h]; exact (detFinThree (mapEqZeroSize S d) b).2

theorem leSupMemUnivLt_4 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb0Impl : b 0 ≠ 0) (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : maxCoordinateValuation w b ≠ 0 := valueNeZero_605 w b hb0Impl
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : firstPairValuationRatio w b = 1 := by
      unfold firstPairValuationRatio; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem xLeY_24 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : primrecSucc x = 0) (hPrimrecSuccEqZero_9 : primrecSucc y = 0)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (xLtY hy h).le
  · exact (aEqB_16 hx hy h (h0x.trans hPrimrecSuccEqZero_9.symm)).le

theorem maxIdentity_106 {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem maxIdentity_172 (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem maxIdentity_146 (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem maxIdentity_171 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (hsbImpl : SubMatrixRelEqCases D b) (hX : primrecSucc X = 0) (hClosedBallMembership : X ≠ 0)
    (maxNonnegative_9 : maxNonnegative_3 D (S.w d) (S.δ d) b ≤ X ^ 2) (hz0Impl : maxNonnegative_3 D (S.w d) (S.δ d) b ≠ 0)
    (valuationInProof_93 : logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) b) =
      logLeNatAbs ((S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) ^ 2))
    (hcaseImpl : (firstPairValuationRatio S.finsuppStrictBound b = 1 ∧ ToMultisetCondition D S.finsuppStrictBound (S.δ d) b) ∨
      (firstPairValuationRatio S.finsuppStrictBound b < 1 ∧ firstWronskianRatio D S.finsuppStrictBound b < firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b ∧
        scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) b 2 ≤ firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b)) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) b) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b) (S.finsuppStrictBound 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hValuationIdentity_23, hMaxNonnegativeEqBy⟩ := detFinThree_10 S d b hsbImpl valuationInProof_93
  have hLeAntisymmIdentity_3 : ∀ k : Fin 4,
      equivPermLam k b 0 ^ 8 + equivPermLam k b 3 ^ 8 = equivPermLam k b 1 ^ 8 + equivPermLam k b 2 ^ 8 := by
    intro k; have e := hsbImpl.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have hKNeIdeal : ∀ k j, equivPermLam k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact hsbImpl.ne 0 | exact hsbImpl.ne 1 | exact hsbImpl.ne 2 | exact hsbImpl.ne 3
  choose c hcvImpl hcf using fun k => castSuccEqDerivative D (S.w d) (S.δ d) (equivPermLam k b) (hLeAntisymmIdentity_3 k)
  have hValuationDistinct_22 : ∀ k, S.finsuppStrictBound (equivPermLam k b (Fin.castSucc (c k))) = maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) := fun k =>
    primrecSuccValuationEq S d (equivPermLam k b) _ (hKNeIdeal k) (hcvImpl k)
  have sV : AtTopCondition (univSup_4 D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam k b) (c k))) := by
    unfold univSup_4
    refine AtTopCondition.submoduleEqTop _ fun k _ => ?_
    rw [hcf k]
    exact (detFinThree (mapEqZeroSize S d) _).mul (mapEqZeroSize S d _)
  have hp : coordinateWronskian D b 0 1 ≠ 0 := hsbImpl.atTopAlgebraMap 0 1 (by decide)
  have hValuationDistinct_50 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have matrixInj_2 := valueNeZero_678 S.finsuppStrictBound b (hsbImpl.ne 0)
  have hDetFinThree_10 := valueNeZero_425 D S.finsuppStrictBound b (hsbImpl.ne 0) hp
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ : ∃ intermediateFieldFrame, intermediateFieldFrame = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 := ⟨_, rfl⟩
  have hMulNeZeroDistinct_12 : intermediateFieldFrame ≠ 0 := hR0Impl ▸ mul_ne_zero hValuationDistinct_50 (pow_ne_zero _ (mul_ne_zero matrixInj_2 hDetFinThree_10))
  have hA : primrecSucc (maxCoordinateValuation S.finsuppStrictBound b) = 0 := primrecSuccEqZero_128 _ fun i _ => S.hPrimrecSuccEqZero _
  have hPrimrecSuccIdentity_26 : primrecSucc (maxWronskianRatio D S.finsuppStrictBound b) = 0 :=
    primrecSuccEqZero_114 (primrecSuccEqZero_128 _ fun i _ => S.hPrimrecSuccEqZero _) (primrecSuccEqZero_54 hA 2)
  have hPrimrecSuccEqUnfold : primrecSucc (firstPairValuationRatio S.finsuppStrictBound b) = 0 := primrecSuccEqZero_114 (primrecSuccEqZero_129 (S.hPrimrecSuccEqZero _) (S.hPrimrecSuccEqZero _)) hA
  have hPrimrecSuccIdentity_54 : primrecSucc intermediateFieldFrame = 0 := hR0Impl ▸ primrecSuccEqZero_123 (S.hPrimrecSuccEqZero _)
    (primrecSuccEqZero_54 (primrecSuccEqZero_123 hPrimrecSuccEqUnfold hPrimrecSuccIdentity_26) 2)
  have matrixInProof_54 : AtTopCondition (S.w d 2 * (firstPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2) intermediateFieldFrame := by
    rw [hR0Impl, twoNeZeroSizeEq S d]
    exact (AtTopCondition.reflImpl _).mul (((maxInProof_111 (mapEqZeroSize S d) b).mul (detFinThree_5 D (mapEqZeroSize S d) b)).pow 2)
  have l1 : logLeNatAbs (intermediateFieldFrame ^ 2) ≤ logLeNatAbs (X ^ 2) := by
    rw [← (matrixInProof_54.pow 2).2, ← valuationInProof_93]; exact negLeNegIffLogLeLogLe hz0Impl maxNonnegative_9
  have l2Impl : logLeNatAbs intermediateFieldFrame ≤ logLeNatAbs X := by
    rw [sq, sq, mulBoundInProof_5 hMulNeZeroDistinct_12 hMulNeZeroDistinct_12, mulBoundInProof_5 hClosedBallMembership hClosedBallMembership] at l1; linarith
  have commuteInProof_57 : intermediateFieldFrame ≤ X := xLeY_24 hMulNeZeroDistinct_12 hClosedBallMembership hPrimrecSuccIdentity_54 hX l2Impl
  have hEX : S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2 ≤ S.finsuppStrictBound 2 * X := by
    have e4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
    rw [e4, mul_assoc, ← hR0Impl]
    exact mul_le_mul' le_rfl commuteInProof_57
  have hV : max (Finset.univ.sup fun k =>
      maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam k b) (c k)))
        (S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) =
      max (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) (S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) := by
    rcases hcaseImpl with ⟨hUnfoldIdentity_7, hradImpl⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := hradImpl
      rw [ToMultisetCondition, if_neg (by rw [hUnfoldIdentity_7]; exact lt_irrefl 1)] at hr
      obtain ⟨detFinThree_17, hnb, hnn, -⟩ := hr
      obtain ⟨hNonnegative_2, hNonnegative, -, hunit⟩ := nonnegativeInProof_6 D S.finsuppStrictBound (S.δ d) b hsbImpl hMaxNonnegativeEqBy
      have hu := hunit hUnfoldIdentity_7 detFinThree_17 hnb
      rw [hUnfoldIdentity_7, one_pow, mul_one] at hNonnegative_2 hNonnegative
      have hD := mulBoundInProof_464 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl (hu 2) (hu 3) hMaxNonnegativeEqBy
      rw [hUnfoldIdentity_7, mul_one] at hD
      have hE := mulBoundInProof_372 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hu hMaxNonnegativeEqBy
      have hF := maxBound_134 D S.finsuppStrictBound (S.δ d) b hsbImpl hu hnn
      have hm : max (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) b 0) (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) b 2) ≤
          S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound b := max_le hE hD
      have hjm : maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) b ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound b := by
        unfold maxScaledMinorRatio
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : NonnegativeCondition D S.finsuppStrictBound (S.δ d) b := ⟨hsbImpl, hu, hNonnegative, hNonnegative_2, hjm⟩
      rw [hUnfoldIdentity_7, one_mul]
      refine maxIdentity_172 _ fun k => ?_
      obtain ⟨hg', -, valuationEp, hnn'⟩ := nonnegativeIdentity_11 D S.finsuppStrictBound (S.δ d) b hg k
      have hG := maxIdentity_117 D S.finsuppStrictBound (S.δ d) (equivPermLam k b) S.small hg'
      have hH := maxIdentity_202 D S.finsuppStrictBound (S.δ d) (equivPermLam k b) S.small hg'
      rw [valuationEp, hnn'] at hG hH
      rcases cIdentity_39 (c k) with h | h | h <;> rw [h]
      · rw [equivPermIdentity_21]; exact hG
      · rw [equivPermIdentity_45]; exact hH.2
      · rw [equivPermIdentity_40]; exact hH.1
    ·
      obtain ⟨hNonnegative_2, hNonnegative, h23, -⟩ := nonnegativeInProof_6 D S.finsuppStrictBound (S.δ d) b hsbImpl hMaxNonnegativeEqBy
      obtain ⟨hb2, coeffInProof_53⟩ := h23 hem
      have hPowEqRpowLeRpow := mulBoundInProof_464 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hb2 coeffInProof_53 hMaxNonnegativeEqBy
      have hjm := charZeroCharZeroOfInjectiveAlgebraLe_2 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hem hpn hmn hMaxNonnegativeEqBy
      have hK := maxIdentity_164 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hem hpn hPowEqRpowLeRpow hjm
        hNonnegative_2 hNonnegative hb2 coeffInProof_53 hMaxNonnegativeEqBy
      obtain ⟨analyticAtInProof, l1⟩ := leSupMemUnivLt_4 S.finsuppStrictBound b (hsbImpl.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := hValuationDistinct_22 0
        rcases cIdentity_39 (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt analyticAtInProof)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := hValuationDistinct_22 1
        rw [finCasesEquivPermEq] at v
        rcases cIdentity_39 (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt analyticAtInProof)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          maxCoordinateValuation S.finsuppStrictBound (equivPermLam k b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam k b) (c k)) ≤
            max (pairedWronskianRatio D S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) (S.finsuppStrictBound 4 * (firstPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound b) ^ 2) := by
        intro k hk
        have v := hValuationDistinct_22 k
        rw [finCasesEquivPermEq] at v ⊢
        exact equivPermLeMax_6 hR D S.finsuppStrictBound (S.δ d) b S.small hValuationIdentity_23 S.hPrimrecSuccEqZero hsbImpl hem hpn hPowEqRpowLeRpow hjm hNonnegative_2
          hNonnegative hb2 coeffInProof_53 hMaxNonnegativeEqBy k hk (c k) v
      refine maxIdentity_146 _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (maxCoordinateValuation S.finsuppStrictBound (equivPermLam 0 b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam 0 b) (c 0)))
        (maxCoordinateValuation S.finsuppStrictBound (equivPermLam 1 b) * S.finsuppStrictBound (equivPerm_38 D (S.δ d) (equivPermLam 1 b) (c 1)))) _ = _
      rw [hc0, hc1, equivPermIdentity_40, equivPermIdentity_40, finCasesEquivPermEq,
        finCasesEquivPermEq]
      exact hK
  rw [maxIdentity_194 sV,
    maxIdentity_194 ((nonnegativeInProof_7 D (mapEqZeroSize S d) b).mul (detFinThree_5 D (mapEqZeroSize S d) b)),
    maxIdentity_106 hV hEX]

theorem charZeroCharZeroOfInjectiveAlgebra_38 : IsAlgClosedCharZeroCondition_27 := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ valuationInProof_93
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  have hT0Impl := hT K F D S a z X hz hs
  have hx := ((carrierInProof_16 q).2 hd).1
  refine maxIdentity_171 hR S d _ X (carrierInProof_16 q).1 hB.2.1 hB.1 ?_ ?_ valuationInProof_93
    (algebraMapIdentity_557 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (hT0Impl.2 d).1

end MaxMaxMaxCommPosbTheory_2


theorem maxIdentity_227 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hMatrixGt_2 : ¬ ((∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) ↔
      (∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
        DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)))) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  exact maxIdentity_149 MaxMaxMaxCommPosbTheory_2.charZeroCharZeroOfInjectiveAlgebra_38 hR hC hT S a z X hz hs hB d h0 hMatrixGt_2

def detFinThree_6 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def detFinThree_7 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem mulIdentity_1476 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : subMemSubmodule a ζ q j = detFinThree_7 ζ q j * a (detFinThree_6 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, detFinThree_7, detFinThree_6]

theorem iIdentity_28 : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, detFinThree_6 q j = i := by
  decide

theorem oneIdentity_205 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem unfoldOneIdentityEq_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (subMemSubmodule a ζ q j) = w (a (detFinThree_6 q j)) := by
  have hc : w (detFinThree_7 ζ q j) = 1 := by
    unfold detFinThree_7; split_ifs
    · exact oneIdentity_205 w hζ
    · exact w.map_one
  rw [mulIdentity_1476, w.map_mul, hc, one_mul]

theorem unfoldLeAntisymmEq_37 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [unfoldOneIdentityEq_2 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := iIdentity_28 q i
    rw [← unfoldOneIdentityEq_2 w a hζ]
    exact Finset.le_sup (f := fun j => w (subMemSubmodule a ζ q j)) (Finset.mem_univ j)

theorem mulIdentity_1432 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    coordinateWronskian D (subMemSubmodule a ζ q) i j =
      detFinThree_7 ζ q i * detFinThree_7 ζ q j * coordinateWronskian D a (detFinThree_6 q i) (detFinThree_6 q j) := by
  have hc : ∀ k, D (detFinThree_7 ζ q k) = 0 := by
    intro k; unfold detFinThree_7; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [coordinateWronskian, mulIdentity_1476, D.leibniz, hc, smul_eq_mul]
  ring

theorem unfoldOneIdentityEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 : ∀ k, w (detFinThree_7 ζ q k) = 1 := by
    intro k; unfold detFinThree_7; split_ifs
    · exact oneIdentity_205 w hζ
    · exact w.map_one
  have hvImpl : ∀ i j, w (coordinateWronskian D (subMemSubmodule a ζ q) i j) =
      w (coordinateWronskian D a (detFinThree_6 q i) (detFinThree_6 q j)) := by
    intro i j
    rw [mulIdentity_1432 D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_37 w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [hvImpl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D a p.1 p.2))
      (Finset.mem_univ (detFinThree_6 q p.1, detFinThree_6 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := iIdentity_28 q p.1
    obtain ⟨j, hj⟩ := iIdentity_28 q p.2
    have : w (coordinateWronskian D a p.1 p.2) = w (coordinateWronskian D (subMemSubmodule a ζ q) i j) := by rw [hvImpl, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem valueNeZero_371 {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : subMemSubmodule a ζ q j ≠ 0 := by
  rw [mulIdentity_1476]
  refine mul_ne_zero ?_ (ha _)
  unfold detFinThree_7; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem valuePos_253 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < maxCoordinateValuation w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem oneBound_258 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : firstPairValuationRatio w b ≤ 1 := by
  unfold firstPairValuationRatio
  rw [div_le_one₀ (valuePos_253 w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem valueNeZero_361 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : firstPairValuationRatio w b ≠ 0 := by
  unfold firstPairValuationRatio
  refine div_ne_zero ?_ (valuePos_253 w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem valueNeZero_477 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) : maxWronskianRatio D w a ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero 2 (valuePos_253 w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.atTopAlgebraMap 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem oneIdentity_252 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = maxCoordinateValuation w b)
    (hl : w (b 0) < maxCoordinateValuation w b ∨ w (b 1) < maxCoordinateValuation w b) : eighthPowerGapRatio w b = 1 := by
  have hn := (valuePos_253 w b hb).ne'
  unfold eighthPowerGapRatio eighthPowerDifference
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = maxCoordinateValuation w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = maxCoordinateValuation w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem finCasesEq_23 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : existsFrameFlat (subMemSubmodule a ζ (i, !s)) = subMemSubmodule a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, existsFrameFlat]

theorem qDistinct_2 : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      detFinThree_6 q j = detFinThree_6 c j' := by
  decide

theorem valueEqZero_1409 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_13]; rfl

theorem qEqC {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ c) < 1)
    (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q)) : q = c := by
  have hcd : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ c) < 1 := oneStrictBound_86 S d _ hc
  by_cases h : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) < 1
  · exact qIdentity_28 (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold ToMultisetCondition at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, finCasesEq_23] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := qDistinct_2 q c e' e
  have hb0Impl : subMemSubmodule a ζ q 0 ≠ 0 := valueNeZero_371 a hζ hs.ne q 0
  have hc0 : subMemSubmodule a ζ c 0 ≠ 0 := valueNeZero_371 a hζ hs.ne c 0
  have hUnfoldIdentity_7 : firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) = 1 :=
    le_antisymm (oneBound_258 _ _ hb0Impl) (not_lt.mp h)
  have hnd := (valuePos_253 (S.w d) _ hb0Impl).ne'
  have hm : max (S.w d (subMemSubmodule a ζ q 0)) (S.w d (subMemSubmodule a ζ q 1)) = maxCoordinateValuation (S.w d) (subMemSubmodule a ζ q) :=
    (div_eq_one_iff_eq hnd).mp hUnfoldIdentity_7
  have finsuppSingle_53 : S.finsuppStrictBound (subMemSubmodule a ζ c j') < maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ c) := by
    have hcc := hc
    unfold firstPairValuationRatio at hcc
    rw [div_lt_one₀ (valuePos_253 _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (a i))
  have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
  rw [unfoldLeAntisymmEq_37 S.finsuppStrictBound a hζ, hk'] at finsuppSingle_53
  have e1 : logLeNatAbs (maxCoordinateValuation (S.w d) a) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound a) := (detFinThree (fun g => mapEqZeroSize S d g) a).2
  have hlt : logLeNatAbs (S.w d (subMemSubmodule a ζ q j)) < logLeNatAbs (maxCoordinateValuation (S.w d) (subMemSubmodule a ζ q)) := by
    rw [S.size d, unfoldOneIdentityEq_2 S.finsuppStrictBound a hζ q j, hj, ← unfoldOneIdentityEq_2 S.finsuppStrictBound a hζ c j',
      unfoldLeAntisymmEq_37 (S.w d) a hζ q, e1, hk']
    exact withZeroNeZeroIffExistsLt ((S.finsuppStrictBound.ne_zero_iff).mpr (valueNeZero_371 a hζ hs.ne c j')) (S.hPrimrecSuccEqZero _)
      (S.hPrimrecSuccEqZero _) finsuppSingle_53
  have hlt' : S.w d (subMemSubmodule a ζ q j) < maxCoordinateValuation (S.w d) (subMemSubmodule a ζ q) := xLtY hnd hlt
  have h1 := oneIdentity_252 (S.w d) _ hb0Impl hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem notAlgebraMap_4 (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hlowImpl : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤
      xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) :
    ¬ DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro algebraMapInProof_156
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  have constantCoeffDivisibility := ((carrierInProof_16 q).2 hq).1
  obtain ⟨-, argumentInProof⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := argumentInProof d
  have hw : ∀ g, AtTopCondition (S.w d g) (S.finsuppStrictBound g) := fun g => mapEqZeroSize S d g
  have hb0Impl := valueNeZero_371 a hζ hs.ne q 0
  have hR := ((hw 2).mul (((maxInProof_111 hw (subMemSubmodule a (algebraMap K F z) q)).mul
    (detFinThree_5 D hw (subMemSubmodule a (algebraMap K F z) q))).pow 2)).pow 2
  rw [unfoldOneIdentityEq D S.finsuppStrictBound a hζ hD q] at hR
  have h2 : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr two_ne_zero
  have hL : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (valueNeZero_361 S.finsuppStrictBound _ hb0Impl) (valueNeZero_477 S.finsuppStrictBound a hs))
  have eRImpl : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 =
      (S.finsuppStrictBound 2 * S.finsuppStrictBound 2) * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) ≤
      logLeNatAbs ((S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2) := by
    rw [← hlg, constantCoeffDivisibility, ← hR.2]
    exact negLeNegIffLogLeLogLe (by rw [← constantCoeffDivisibility]; exact hxd) algebraMapInProof_156
  have l2Impl := negLeNegIffLogLeLogLe hL hlowImpl
  rw [eRImpl, mulBoundInProof_5 (mul_ne_zero h2 h2) hL, mulBoundInProof_5 h2 h2] at l1
  have expLeNorm : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := withZeroNeZeroIffExistsLt h2 (S.hPrimrecSuccEqZero 2) (S.hPrimrecSuccEqZero 1) (by rw [S.finsuppStrictBound.map_one]; exact S.small)
    rwa [S.finsuppStrictBound.map_one, valueEqZero_1409] at this
  linarith

theorem equivPermIdentity_49 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : equivPerm_6 D δ ![c 0, c 2, c 1, c 3] = equivPerm_6 D δ c := by
  simp [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove]
  ring

theorem powEqAddIdentity {F : Type} [Field F] (x0 x1 x2Impl powBoundInProof_2 m1 prodEqMul H invPosCastPosLt hNonnegativeEqKey_2 addIdentity_62 hNonnegativeEqKey hNonnegativeEqLeMaxRight : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : x2Impl ≠ 0) (h3 : powBoundInProof_2 ≠ 0)
    (hR0Impl : x0 ^ 7 * addIdentity_62 = x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight)
    (hQ1Impl : x0 ^ 7 * powBoundInProof_2 * invPosCastPosLt = x1 * x2Impl ^ 7 * hNonnegativeEqLeMaxRight - (x0 ^ 8 - x1 ^ 8) * hNonnegativeEqKey)
    (hQ2Impl : x0 ^ 7 * powBoundInProof_2 * hNonnegativeEqKey_2 = x2Impl * x1 ^ 7 * hNonnegativeEqKey - (x0 ^ 8 - x2Impl ^ 8) * hNonnegativeEqLeMaxRight)
    (hM : x1 ^ 7 * prodEqMul + x2Impl ^ 7 * m1 = H * addIdentity_62) :
    (x0 ^ 7 * prodEqMul ^ 2 + hNonnegativeEqKey * (x2Impl ^ 8 * powBoundInProof_2 * invPosCastPosLt + (x0 ^ 8 - x1 ^ 8) * x0 * hNonnegativeEqKey)) / x2Impl ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + hNonnegativeEqLeMaxRight * (x1 ^ 8 * powBoundInProof_2 * hNonnegativeEqKey_2 + (x0 ^ 8 - x2Impl ^ 8) * x0 * hNonnegativeEqLeMaxRight)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - x2Impl ^ 8)) * addIdentity_62 * (x2Impl ^ 7 * hNonnegativeEqLeMaxRight - x1 ^ 7 * hNonnegativeEqKey) +
        2 * H * (prodEqMul * hNonnegativeEqKey * x1 ^ 14 - m1 * hNonnegativeEqLeMaxRight * x2Impl ^ 14)) / (x1 ^ 14 * x2Impl ^ 14) := by
  have e1 : m1 = (H * addIdentity_62 - x1 ^ 7 * prodEqMul) / x2Impl ^ 7 := by
    field_simp
    linear_combination hM
  have hMulIdentity_32 : addIdentity_62 = (x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight) / x0 ^ 7 := by
    field_simp
    linear_combination hR0Impl
  have hPermIdentity : invPosCastPosLt = (x1 * x2Impl ^ 7 * hNonnegativeEqLeMaxRight - (x0 ^ 8 - x1 ^ 8) * hNonnegativeEqKey) / (x0 ^ 7 * powBoundInProof_2) := by
    field_simp
    linear_combination hQ1Impl
  have hPowEqLinearCombination : hNonnegativeEqKey_2 = (x2Impl * x1 ^ 7 * hNonnegativeEqKey - (x0 ^ 8 - x2Impl ^ 8) * hNonnegativeEqLeMaxRight) / (x0 ^ 7 * powBoundInProof_2) := by
    field_simp
    linear_combination hQ2Impl
  subst e1
  subst hMulIdentity_32
  subst hPermIdentity
  subst hPowEqLinearCombination
  field_simp
  ring

theorem mulBoundInProof_302 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem powBoundInProof_1141 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem equivPermLeMax_4 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (h0 : w (c 0) < maxCoordinateValuation w c) (h1 : w (c 1) = maxCoordinateValuation w c)
    (h2' : w (c 2) = maxCoordinateValuation w c) :
    maxCoordinateValuation w c * w (equivPerm_8 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (hNeInProof 1)
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hc4Impl : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => powBoundInProof_1141 w (hci i) 4
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
      simp only [maxWronskianRatio]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    intro k
    have h : scaledMinorValuationRatio D w δ c k ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)
    have e : scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 = w (scaledDifferentialMinor D δ c k) := by
      simp only [scaledMinorValuationRatio]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have hMonoIdentity_14 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  have hR0Impl : c 0 ^ 7 * coordinateWronskian D c 0 3 = c 1 ^ 7 * coordinateWronskian D c 1 3 + c 2 ^ 7 * coordinateWronskian D c 2 3 := by
    simp only [coordinateWronskian]
    linear_combination D (c 3) * heq - c 3 * hMonoIdentity_14
  have hQ1Impl : c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 =
      c 1 * c 2 ^ 7 * coordinateWronskian D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * coordinateWronskian D c 1 3 := by
    simp only [coordinateWronskian]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * hMonoIdentity_14
  have hQ2Impl : c 0 ^ 7 * c 3 * coordinateWronskian D c 0 2 =
      c 2 * c 1 ^ 7 * coordinateWronskian D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * coordinateWronskian D c 2 3 := by
    simp only [coordinateWronskian]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * hMonoIdentity_14
  have hM : c 1 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 0 3 := by
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * hMonoIdentity_14
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have arithmeticAllDegreesForm := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at arithmeticAllDegreesForm
  have key : equivPerm_8 D δ c - equivPerm_8 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : equivPerm_8 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * scaledDifferentialMinor D δ c 1 ^ 2 + coordinateWronskian D c 2 3 *
        (c 1 ^ 8 * c 3 * coordinateWronskian D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * coordinateWronskian D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + coordinateWronskian D c 1 3 *
        (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * coordinateWronskian D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact powEqAddIdentity (c 0) (c 1) (c 2) (c 3) (scaledDifferentialMinor D δ c 1) (scaledDifferentialMinor D δ c 2) H (coordinateWronskian D c 0 1)
      (coordinateWronskian D c 0 2) (coordinateWronskian D c 0 3) (coordinateWronskian D c 1 3) (coordinateWronskian D c 2 3) (hNeInProof 0) (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
      hR0Impl hQ1Impl hQ2Impl hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at arithmeticAllDegreesForm
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize hNdImpl : maxCoordinateValuation w c = N at *
  generalize argumentInProof : max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) = T at *
  generalize hNatDegreeLeN : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize hNatDegreeLeN_2 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize differentiableAtInProof_33 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := hNatDegreeLeN ▸ w.map_sub_le (hc4Impl 0) (hc4Impl 1)
  have hQ : w Q ≤ N ^ 4 := hNatDegreeLeN_2 ▸ w.map_sub_le (hc4Impl 0) (hc4Impl 2)
  have hG : w G ≤ N ^ 4 :=
    differentiableAtInProof_33 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hc4Impl 0) (hc4Impl 3)) (hc4Impl 1)) (hc4Impl 2)
  have hYbEqLam : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((mulBoundInProof_302 w hP hQ).trans_eq (by rw [← pow_add]))
      ((mulBoundInProof_302 w hG (hc4Impl 3)).trans_eq (by rw [← pow_add]))
  generalize differentiableOnBall_3 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := arithmeticAllDegreesForm
  have boundedDegree_138 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' hEquivEqBy)) hYbEqLam
  have hZImpl : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_302 w (mulBoundInProof_302 w (mulBoundInProof_302 w hP hQ) hG) (hc4Impl 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (mulBoundInProof_302 w hYbEqLam (powBoundInProof_1141 w (hc4Impl 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (mulBoundInProof_302 w (mulBoundInProof_302 w hP hQ)
        (w.map_add_le (mulBoundInProof_302 w (hc4Impl 1) hQ) (mulBoundInProof_302 w (hc4Impl 2) hP))).trans_eq
        (by simp only [← pow_add])
    have a4Impl : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (mulBoundInProof_302 w (mulBoundInProof_302 w (mulBoundInProof_302 w
        (mulBoundInProof_302 w hEquivEqBy hP) hQ) (hc4Impl 1)) (hc4Impl 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) a4Impl
  have hPowEqBy_788 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := powBoundInProof_1141 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            mulBoundInProof_302 w (mulBoundInProof_302 w le_rfl hr) hYbEqLam
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' hEquivEqBy)
    · exact mulBoundInProof_302 w le_rfl hZImpl
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (mulBoundInProof_302 w (mulBoundInProof_302 w hPowEqBy_788 (hplImpl 0 3))
        (w.map_sub_le (mulBoundInProof_302 w (powBoundInProof_1141 w (hci 2) 7) (hplImpl 2 3))
          (mulBoundInProof_302 w (powBoundInProof_1141 w (hci 1) 7) (hplImpl 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (mulBoundInProof_302 w (mulBoundInProof_302 w le_rfl boundedDegree_138)
        (w.map_sub_le
          (mulBoundInProof_302 w (mulBoundInProof_302 w (hmi 2) (hplImpl 1 3))
            (powBoundInProof_1141 w (hci 1) 14))
          (mulBoundInProof_302 w (mulBoundInProof_302 w (hmi 1) (hplImpl 2 3))
            (powBoundInProof_1141 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * coordinateWronskian D c 0 3 *
          (c 2 ^ 7 * coordinateWronskian D c 2 3 - c 1 ^ 7 * coordinateWronskian D c 1 3) +
        2 * H * (scaledDifferentialMinor D δ c 2 * coordinateWronskian D c 1 3 * c 1 ^ 14 - scaledDifferentialMinor D δ c 1 * coordinateWronskian D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem leSupMemUnivEq_6 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ maxCoordinateValuation w c)
    (h1 : w (c 1) ≠ maxCoordinateValuation w c) : w (c 2) = maxCoordinateValuation w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ maxCoordinateValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : maxCoordinateValuation w c = w (c i) := hi
  have h3 : w (c 3) = maxCoordinateValuation w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ maxCoordinateValuation w c → w (c j) ^ 8 < maxCoordinateValuation w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = maxCoordinateValuation w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem addIdentity_663 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem castOfNatAddNegCancelLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem subLtOne_48 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := oneIdentity_205 w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have hPowEqBy_453 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have a4Impl : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact hPowEqBy_453 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt a4Impl (hPowEqBy_453 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (hPowEqBy_453 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact hPowEqBy_453 0)

theorem powBoundInProof_1303 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := oneIdentity_205 w hζ
  have hRootNeValuation : (2 : F) ≠ 0 := two_ne_zero
  have hw2Impl : w 2 ≠ 0 := (w.ne_zero_iff).mpr hRootNeValuation
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := castOfNatAddNegCancelLe w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (subLtOne_48 w h2 hζ)
  have e8 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [e8] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hEquivEqBy
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have hExpBound_9 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr hw2Impl)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self hRootNeValuation]
      ring
    rw [e]
    exact w.map_sub_le hExpBound_9 hA
  have e6 : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← e6, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem powBoundInProof_994 {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 hNonnegativeEqKey hNonnegativeEqLeMaxRight detFinThree_30 detFinThree_34 e1 e3Impl : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (hc2Impl : w c2 ≤ N) (h13 : w hNonnegativeEqKey ≤ Q * N ^ 2) (h23 : w hNonnegativeEqLeMaxRight ≤ Q * N ^ 2)
    (h21 : w detFinThree_30 ≤ Q * N ^ 2) (h32 : w detFinThree_34 ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (hExpIdentity_2 : w e3Impl ≤ w 2 * N) :
    w ((4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) + 4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) +
      2 * z ^ 2 * t * M * (c2 * hNonnegativeEqKey) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * hNonnegativeEqKey) ^ 2 -
      2 * z ^ 4 * c1 * c2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' hEquivEqBy hEquivEqBy
  have hPowEqMapPow_3 : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have htle : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans hEquivEqBy) hPowEqMapPow_3.le
  have hE2Impl : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans hEquivEqBy) (by rw [w.map_mul, hPowEqMapPow_3, mul_one]; exact hEquivEqBy)
  have hP : w (c2 * hNonnegativeEqKey) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w hNonnegativeEqKey ≤ N * (Q * N ^ 2) := mul_le_mul' hc2Impl h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (e3Impl * detFinThree_30 + e1 * detFinThree_34) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w e3Impl * w detFinThree_30 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' hExpIdentity_2 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w detFinThree_34 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (e3Impl * detFinThree_30 + e1 * detFinThree_34) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) + 4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have hinImpl : w (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * hNonnegativeEqKey) ≤ 1 * (Q * N ^ 3) := mul_le_mul' htle hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' hEquivEqBy hinImpl
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' hEquivEqBy le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * hNonnegativeEqKey)) + 4 * z * (e3Impl * detFinThree_30 + e1 * detFinThree_34))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * hNonnegativeEqKey)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * hNonnegativeEqKey)) = w 2 * w t * w M * w (c2 * hNonnegativeEqKey) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl htle) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have t3Impl : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * hNonnegativeEqKey) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht hE2Impl) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have univPiFinset : w (2 * z ^ 4 * c1 * c2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * hNonnegativeEqKey * hNonnegativeEqLeMaxRight) = w 2 * w c1 * w c2 * w hNonnegativeEqKey * w hNonnegativeEqLeMaxRight := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) hc2Impl) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) t3Impl) univPiFinset

theorem equivPermIdentity_27 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = maxCoordinateValuation w c) :
    ∃ u : F, w u = 1 ∧ maxCoordinateValuation w c * w (equivPerm_6 D δ (evalEqZero_3 (algebraMap K F y) 2 c) - u * equivPerm_6 D δ c) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := powBoundInProof_1303 (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ aevalMvPolynomial_21 ht ⊢
  have hw := oneIdentity_205 w hζ
  have hMaxBound_2 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, aevalMvPolynomial_21, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := hNeInProof 0
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h1 : w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaledDifferentialMinor D δ c 0) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    have h1 : scaledMinorValuationRatio D w δ c 0 ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 0)
    have h3 : w (scaledDifferentialMinor D δ c 0) = scaledMinorValuationRatio D w δ c 0 * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [addIdentity_663] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * maxCoordinateValuation w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have pairIdentity : evalEqZero_3 ζ 2 c 0 = c 0 := rfl
  have f1 : evalEqZero_3 ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : evalEqZero_3 ζ 2 c 2 = c 2 := rfl
  have f3Impl : evalEqZero_3 ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have hidImpl : equivPerm_6 D δ (evalEqZero_3 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (equivPerm_6 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [equivPerm_6, addIdentity_663, pairIdentity, f1, f2, f3Impl, coordinateWronskian, hMaxBound_2]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := powBoundInProof_994 w (maxCoordinateValuation w c) (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (hplImpl 1 3) (hplImpl 2 3) (hplImpl 2 1) (hplImpl 3 2) hmi (he 1) (he 3)
  rw [← hidImpl] at hT
  have e : equivPerm_6 D δ (evalEqZero_3 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (equivPerm_6 D δ c * c 0 ^ 7) =
      (equivPerm_6 D δ (evalEqZero_3 ζ 2 c) - ζ ^ 4 * equivPerm_6 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have h6Impl : (0 : Γ) < maxCoordinateValuation w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 inlInr)
  have e2 : maxCoordinateValuation w c * w (equivPerm_6 D δ (evalEqZero_3 ζ 2 c) - ζ ^ 4 * equivPerm_6 D δ c) =
      w (equivPerm_6 D δ (evalEqZero_3 ζ 2 c) - ζ ^ 4 * equivPerm_6 D δ c) * maxCoordinateValuation w c ^ 7 / maxCoordinateValuation w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 inlInr)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ h6Impl]
  calc _ ≤ w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 6) := hT
    _ = w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 * maxCoordinateValuation w c ^ 6 := (mul_assoc _ _ _).symm

theorem powBoundInProof_1719 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := oneIdentity_205 w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have hw2Impl : w 2 ≠ 0 := (w.ne_zero_iff).mpr memComplSingletonIff
  have isUnitInProof_123 : w 2 ≤ 1 := h2.le
  have haddImpl := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at haddImpl hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have matrixInProof_243 : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have detMatrix : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le matrixInProof_243 this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hw2Impl)).mp (by rwa [mul_one])
  have hvImpl : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have injectiveNeSubmatrix := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, hvImpl, w.map_mul, hwi, mul_one] at injectiveNeSubmatrix
  have logLeSubmodule := haddImpl 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at logLeSubmodule
  have finitePlaceLeHeight := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at finitePlaceLeHeight
  have e4 : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have b2Impl : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [e4]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le injectiveNeSubmatrix (b2Impl _ logLeSubmodule))
      (b2Impl _ (d1.trans (le_of_eq rfl)))) finitePlaceLeHeight) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hw2Impl)).mp h4
  have hMap_4 := hmul ζ ζ
  rw [hz, mul_one, mul_one] at hMap_4
  have hMap_6 := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at hMap_6
  have hz4Impl : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [hz4Impl] at hMap_6
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le hMap_6 ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem addIdentity_1184 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedCoordinateMinor D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [deletedCoordinateMinor, Matrix.det_fin_three]
  rfl

theorem equivPermIdentity_44 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < maxCoordinateValuation w c)
    (h2' : w (c 2) = maxCoordinateValuation w c) :
    ∃ u : F, w u = 1 ∧ maxCoordinateValuation w c * w (equivPerm_8 D δ (evalEqZero_3 (algebraMap K F y) 2 c) - u * equivPerm_8 D δ c) ≤
      w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ aevalMvPolynomial_21 ⊢
  have hInfinitePlaceIdentity_3 := oneIdentity_205 w hζ
  have hMaxBound_2 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, aevalMvPolynomial_21, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hInfinitePlaceIdentity_3, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (hNeInProof 2)
  have hc : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (coordinateWronskian D c i j) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have h1 : w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm2Impl : w (scaledDifferentialMinor D δ c 2) ≤ max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    have h1 : scaledMinorValuationRatio D w δ c 2 ≤ maxScaledMinorRatio D w δ c :=
      Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ 2)
    have h3 : w (scaledDifferentialMinor D δ c 2) = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3 := by
      unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * maxCoordinateValuation w c := by
    intro i
    have := hmul ζ (c i)
    rw [hInfinitePlaceIdentity_3, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := powBoundInProof_1719 w δ hap h2 memComplSingletonIff hζ
  have isUnitInProof_123 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2Impl := hc 2
  have hc3 := hc 3
  have hPowBound_103 := hP 1 3
  have hnnInProof_3 := hP 0 3
  have hIsIntegralEqBy_8 := hP 0 1
  have he1 := he 1
  have hExpIdentity_2 := he 3
  have hfam : evalEqZero_3 ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [hfam]
  have b0Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have b1Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have b2Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have b3Impl : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have hPowIdentity_267 : coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * coordinateWronskian D c 1 3) := by
    simp only [coordinateWronskian, b1Impl, b3Impl, hMaxBound_2]; ring
  have hPowIdentity_225 : coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * coordinateWronskian D c 0 3 := by
    simp only [coordinateWronskian, b0Impl, b1Impl, hMaxBound_2]; ring
  have hbe : eighthPowerDifference ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [eighthPowerDifference, b0Impl, b1Impl]; linear_combination heq - c 3 ^ 8 * hζ
  have hPowIdentity_218 : c 3 * coordinateWronskian D c 0 1 = c 1 * coordinateWronskian D c 0 3 - c 0 * coordinateWronskian D c 1 3 := by
    simp only [coordinateWronskian]; ring
  have hPowEqBy_254 : scaledDifferentialMinor D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(scaledDifferentialMinor D δ c 2) + ζ ^ 4 * c 0 * coordinateWronskian D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1) +
        ζ ^ 2 * c 0 * coordinateWronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [scaledDifferentialMinor, addIdentity_1184, Function.comp_apply, coordinateWronskian, b0Impl, b1Impl, b3Impl, hMaxBound_2]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : equivPerm_8 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * scaledDifferentialMinor D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + eighthPowerDifference ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            coordinateWronskian D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : equivPerm_8 D δ c = (c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 + coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * coordinateWronskian D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, hPowIdentity_267, hPowIdentity_225, hbe, hPowEqBy_254]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1) +
        ζ ^ 2 * c 0 * coordinateWronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, hInfinitePlaceIdentity_3, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1)
          ≤ 1 * (w 2 * maxCoordinateValuation w c * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, hInfinitePlaceIdentity_3, one_pow, one_mul]
      calc w (c 0) * w (coordinateWronskian D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ maxCoordinateValuation w c * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(scaledDifferentialMinor D δ c 2) + ζ ^ 4 * c 0 * coordinateWronskian D c 1 3) ≤
      max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact hm2Impl) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, hInfinitePlaceIdentity_3, one_pow, one_mul]
    calc w (c 0) * w (coordinateWronskian D c 1 3) ≤ maxCoordinateValuation w c * (max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 2) := by
          gcongr
      _ = max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) * maxCoordinateValuation w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * coordinateWronskian D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * coordinateWronskian D c 0 1) +
        ζ ^ 2 * c 0 * coordinateWronskian D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize coordinateWronskian D c 1 3 = hMulIdentity_33 at hPowBound_103 hPowIdentity_218 hA ⊢
  generalize coordinateWronskian D c 0 3 = detFinThree_40 at hnnInProof_3 hPowIdentity_218 ⊢
  generalize coordinateWronskian D c 0 1 = hMulEqBy_41 at hIsIntegralEqBy_8 hPowIdentity_218 ⊢
  generalize scaledDifferentialMinor D δ c 2 = prodEqMul at hm2Impl hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul +
      2 * ζ ^ 2 * (-prodEqMul + ζ ^ 4 * c 0 * hMulIdentity_33) * E + E ^ 2) -
      2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul +
      2 * ζ ^ 2 * (-prodEqMul + ζ ^ 4 * c 0 * hMulIdentity_33) * E + E ^ 2) -
      2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr inlInr) 14)]
    generalize max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) = M at hPowBound_103 hnnInProof_3 hIsIntegralEqBy_8 hm2Impl hA hE ⊢
    generalize maxCoordinateValuation w c = N at hc0 hc1 hc2Impl hc3 hPowBound_103 hnnInProof_3 hIsIntegralEqBy_8 hm2Impl hA hE ⊢
    generalize -prodEqMul + ζ ^ 4 * c 0 * hMulIdentity_33 = A at hA ⊢
    have hNBound_4 : w (c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * hMulIdentity_33 * prodEqMul) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w hMulIdentity_33 * w prodEqMul ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hInfinitePlaceIdentity_3, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t3Impl : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * hMulIdentity_33 * prodEqMul + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) t3Impl
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * detFinThree_40) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have primrecGtUnpair : w (c 3 ^ 8 * c 0 * hMulIdentity_33) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hInfinitePlaceIdentity_3, one_pow, mul_one]
        calc w 2 * w hMulIdentity_33 * w (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 primrecGtUnpair
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * hMulIdentity_33 * prodEqMul + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * hMulIdentity_33 * (c 2 ^ 8 * c 1 * detFinThree_40 - c 3 ^ 8 * c 0 * hMulIdentity_33))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl hNBound_4
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * hMulIdentity_33 * prodEqMul + ζ ^ 4 * c 0 ^ 9 * hMulIdentity_33 ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * hMulIdentity_33 ^ 2) * heq + (-ζ ^ 4 * hMulIdentity_33 * c 2 ^ 8) * hPowIdentity_218

theorem matrixEqMul_101 {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem succAboveIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a b k = b (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  have h := matrixEqMul_101 (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold deletedCoordinateMinor
  rw [h]
  simp only [coordinateWronskian]

theorem powBoundInProof_1211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (coordinateWronskian D c i j) ≤ P) (k : Fin 4) :
    w (scaledDifferentialMinor D δ (η • c) k - η ^ 3 * scaledDifferentialMinor D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : scaledDifferentialMinor D δ (η • c) k - η ^ 3 * scaledDifferentialMinor D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * coordinateWronskian D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [scaledDifferentialMinor, succAboveIdentity_9, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, coordinateWronskian,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * coordinateWronskian D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * coordinateWronskian D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powLeMax_65 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem mulLeT_5 {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem powIdentity_1058 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (η • c) i j = η ^ 2 * coordinateWronskian D c i j := by
  simp only [coordinateWronskian, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem equivPermLeMax_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (η : F) (hη : w η = 1) (hValueNonneg_21 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (inlInr : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (coordinateWronskian D c i j) ≤ P * N ^ 2) (hJImpl : w (scaledDifferentialMinor D δ c 0) ≤ J * N ^ 3) :
    N * w (equivPerm_6 D δ (η • c) - η⁻¹ * equivPerm_6 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := powBoundInProof_1211 D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, heImpl⟩ : ∃ e, e = scaledDifferentialMinor D δ (η • c) 0 - η ^ 3 * scaledDifferentialMinor D δ c 0 := ⟨_, rfl⟩
  rw [← heImpl] at he
  have hm : scaledDifferentialMinor D δ (η • c) 0 = η ^ 3 * scaledDifferentialMinor D δ c 0 + e := by rw [heImpl]; ring
  have hidImpl : (equivPerm_6 D δ (η • c) - η⁻¹ * equivPerm_6 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * scaledDifferentialMinor D δ c 0 * e + e ^ 2 := by
    unfold equivPerm_6
    rw [hm]
    simp only [powIdentity_1058 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hvImpl := congrArg w hidImpl
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at hvImpl
  have hb := powLeMax_65 w h2 η (scaledDifferentialMinor D δ c 0) e hη N P J hJImpl he
  rw [← hvImpl] at hb
  exact mulLeT_5 7 6 rfl inlInr hb

theorem equivPermLeMax_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (η : F) (hη : w η = 1) (hValueNonneg_21 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (inlInr : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (hc2Impl : c 2 ≠ 0)
    (hP : ∀ i j, w (coordinateWronskian D c i j) ≤ P * N ^ 2) (hJImpl : w (scaledDifferentialMinor D δ c 2) ≤ J * N ^ 3) :
    N * w (equivPerm_8 D δ (η • c) - η⁻¹ * equivPerm_8 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := powBoundInProof_1211 D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, heImpl⟩ : ∃ e, e = scaledDifferentialMinor D δ (η • c) 2 - η ^ 3 * scaledDifferentialMinor D δ c 2 := ⟨_, rfl⟩
  rw [← heImpl] at he
  have hm : scaledDifferentialMinor D δ (η • c) 2 = η ^ 3 * scaledDifferentialMinor D δ c 2 + e := by rw [heImpl]; ring
  have hidImpl : (equivPerm_8 D δ (η • c) - η⁻¹ * equivPerm_8 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * scaledDifferentialMinor D δ c 2 * e + e ^ 2) := by
    unfold equivPerm_8 eighthPowerDifference
    rw [hm]
    simp only [powIdentity_1058 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hvImpl := congrArg w hidImpl
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at hvImpl
  have hb := powLeMax_65 w h2 η (scaledDifferentialMinor D δ c 2) e hη N P J hJImpl he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * scaledDifferentialMinor D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← hvImpl] at hb'
  exact mulLeT_5 14 13 rfl inlInr hb'

theorem maxIdentity_75 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem maxIdentity_222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hNeInProof : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ maxCoordinateValuation w b → w (b 2) ≠ maxCoordinateValuation w b → w (b 1) = maxCoordinateValuation w b) :
    max (derivativeInProof_2 D w δ (algebraMap K F y • b)) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) =
      max (derivativeInProof_2 D w δ b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  have hAlgebraMapEqMapPow_2 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := oneIdentity_205 w hAlgebraMapEqMapPow_2
  have hValueNonneg_21 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : maxCoordinateValuation w (algebraMap K F y • b) = maxCoordinateValuation w b := by simp only [maxCoordinateValuation, hw]
  have inlInr : maxCoordinateValuation w b ≠ 0 := (valuePos_253 w b (hNeInProof 0)).ne'
  have hN : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have hJImpl : ∀ k, w (scaledDifferentialMinor D δ b k) ≤ maxScaledMinorRatio D w δ b * maxCoordinateValuation w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := scaledMinorValuationRatio D w δ b) (Finset.mem_univ k)
    have e : w (scaledDifferentialMinor D δ b k) = scaledMinorValuationRatio D w δ b k * maxCoordinateValuation w b ^ 3 := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold derivativeInProof_2
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = maxCoordinateValuation w b
  · rw [if_pos h0, if_pos h0]
    exact maxIdentity_75 w _ _ _ _ _ hu
      (equivPermLeMax_19 D w δ h2' hap _ hη hValueNonneg_21 hD b _ _ _ inlInr hN h0 (hNeInProof 0) hP (hJImpl 0))
  · rw [if_neg h0, if_neg h0]
    by_cases hc2Impl : w (b 2) = maxCoordinateValuation w b
    · rw [if_pos hc2Impl, if_pos hc2Impl]
      exact maxIdentity_75 w _ _ _ _ _ hu
        (equivPermLeMax_8 D w δ h2' hap _ hη hValueNonneg_21 hD b _ _ _ inlInr hN hc2Impl (hNeInProof 2) hP (hJImpl 2))
    · rw [if_neg hc2Impl, if_neg hc2Impl]
      have hb1 := h1 h0 hc2Impl
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ maxCoordinateValuation w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (coordinateWronskian D ![b 0, b 2, b 1, b 3] i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
        intro i j
        simp only [coordinateWronskian, hs']
        exact hP _ _
      have hsmImpl : scaledDifferentialMinor D δ ![b 0, b 2, b 1, b 3] 2 = scaledDifferentialMinor D δ b 1 := by
        simp only [scaledDifferentialMinor, succAboveIdentity_9]
        rfl
      exact maxIdentity_75 w _ _ _ _ _ hu
        (equivPermLeMax_8 D w δ h2' hap _ hη hValueNonneg_21 hD _ _ _ _ inlInr hsN hb1 (hNeInProof 1) hsP
          (hsmImpl ▸ hJImpl 1))

theorem maxIdentity_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hNeInProof : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (derivativeInProof_2 D w δ (algebraMap K F y • b)) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) =
      max (derivativeInProof_2 D w δ b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) := by
  refine maxIdentity_222 D w δ h2 hap b hNeInProof y hy fun h0 hc2Impl => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : maxCoordinateValuation w ![b 0, b 2, b 1, b 3] = maxCoordinateValuation w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := leSupMemUnivEq_6 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact hc2Impl)
  rw [hsA] at hc
  exact hc

theorem maxIdentity_186 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F)
    (hNeInProof : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (derivativeInProof_2 D w δ (algebraMap K F y • b)) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) =
      max (derivativeInProof_2 D w δ b) (w 2 * max (maxWronskianRatio D w b) (maxScaledMinorRatio D w δ b) ^ 2) :=
  maxIdentity_120 D w δ h2 hap b hNeInProof y hy heq

theorem univIdentity_103 {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem unfoldUnivIdentityEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (scaledDifferentialMinor D δ c' k) = w (scaledDifferentialMinor D δ c (p k))) :
    maxCoordinateValuation w c' = maxCoordinateValuation w c ∧ maxWronskianRatio D w c' = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c' = maxScaledMinorRatio D w δ c := by
  have hN : maxCoordinateValuation w c' = maxCoordinateValuation w c := by
    unfold maxCoordinateValuation
    exact univIdentity_103 _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hN]
    congr 1
    exact univIdentity_103 _ _ (fun q => ⟨(p q.1, p q.2), by simp only [coordinateWronskian, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [coordinateWronskian, hc, hi, hj]⟩)
  · unfold maxScaledMinorRatio
    exact univIdentity_103 _ _ (fun k => ⟨p k, by simp only [scaledMinorValuationRatio, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [scaledMinorValuationRatio, hm, hN]⟩)

theorem finCasesDoneEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c ∧ maxWronskianRatio D w (equivPermLam k c) = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ (equivPermLam k c) = maxScaledMinorRatio D w δ c) ∧
    (maxCoordinateValuation w ![c 0, c 2, c 1, c 3] = maxCoordinateValuation w c ∧ maxWronskianRatio D w ![c 0, c 2, c 1, c 3] = maxWronskianRatio D w c ∧
      maxScaledMinorRatio D w δ ![c 0, c 2, c 1, c 3] = maxScaledMinorRatio D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine unfoldUnivIdentityEq_4 D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor]; congr 1
           simp [deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor, ← mul_neg]; congr 1
           simp [deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine unfoldUnivIdentityEq_4 D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor]; congr 1
           simp [deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor, ← mul_neg]; congr 1
           simp [minor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine unfoldUnivIdentityEq_4 D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor]; congr 1
           simp [deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor, ← mul_neg]; congr 1
           simp [deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine unfoldUnivIdentityEq_4 D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor]; congr 1
         simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [scaledDifferentialMinor, scaledDifferentialMinor, ← mul_neg]; congr 1
         simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem oneStrictBound_101 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem subLtOne_8 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := oneIdentity_205 w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have a4Impl : w (ζ ^ 4 + 1) < 1 := oneStrictBound_101 w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := oneStrictBound_101 w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt a4Impl (e2 2))
  exact oneStrictBound_101 w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem mapNegMapOneLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have memComplSingletonIff_2 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have a4Impl := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 a4Impl
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans memComplSingletonIff_2)
    (a4Impl.trans memComplSingletonIff_2)) le_rfl) a2) a1

theorem mulLeOne_35 (hR : ValuationSubmonoidCondition) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := oneIdentity_205 w hζ
  have hw2Impl : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have hR2Impl := (hR K F w δ h2 hap).2 ζ (subLtOne_8 w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at hR2Impl
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr hw2Impl)]; exact mapNegMapOneLe w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have hcomapImpl : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have submoduleMatrix_8 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have hC3 : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := hR2Impl.trans (max_le hcomapImpl (max_le submoduleMatrix_8 hC3))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem mulBoundInProof_349 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := oneIdentity_205 w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have hOneBound_37 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' hOneBound_37 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem addLeMax_34 {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem maxBound_121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hNeInProof : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) k) ≤
      max (w (scaledDifferentialMinor D δ c k')) (maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2)) := by
  have h1 := oneIdentity_205 w hζ
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have hN2 : maxCoordinateValuation w c ^ 2 ≠ 0 := pow_ne_zero 2 (valuePos_253 w c hNeInProof).ne'
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact hplImpl i j
  have hznImpl : ∀ i j, w (-(ζ * coordinateWronskian D c i j)) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hplImpl i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ maxCoordinateValuation w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ maxCoordinateValuation w c := by rw [w.map_zero]; exact zero_le
  have h00Impl : w (0 : F) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 0 = (-ζ ^ 2) * scaledDifferentialMinor D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * coordinateWronskian D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * coordinateWronskian D c 3 2) := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 1 = (-ζ) * scaledDifferentialMinor D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * coordinateWronskian D c 0 2 + 0 * 0 := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu1 (hG 1) (hplImpl 0 2) h0 h00Impl)
  · refine ⟨2, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 2 = (-ζ ^ 2) * scaledDifferentialMinor D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * coordinateWronskian D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * coordinateWronskian D c 0 3) := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu2 (hG 3) (hznImpl 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 c) 3 = (-ζ) * scaledDifferentialMinor D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-coordinateWronskian D c 0 2) + 0 * 0 := by
      simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, coordinateWronskian, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (addLeMax_34 w hu1 (hG 3) (hn 0 2) h0 h00Impl)

theorem algebraMapEqMax_2 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hNeInProof : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    maxCoordinateValuation w (evalEqZero_3 (algebraMap K F y) 2 c) = maxCoordinateValuation w c ∧
      max (maxWronskianRatio D w (evalEqZero_3 (algebraMap K F y) 2 c)) (maxScaledMinorRatio D w δ (evalEqZero_3 (algebraMap K F y) 2 c)) ≤
        max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : evalEqZero_3 (algebraMap K F y) 2 c = subMemSubmodule c (algebraMap K F y) (2, false) := by
    simp [subMemSubmodule, resultantIffRoots]
  have hN : maxCoordinateValuation w (evalEqZero_3 (algebraMap K F y) 2 c) = maxCoordinateValuation w c := by
    rw [hch]; exact unfoldLeAntisymmEq_37 w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, unfoldOneIdentityEq D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := mulLeOne_35 hR K w δ h2 hap hζ
  have hpos := valuePos_253 w c (hNeInProof 0)
  have hp3 : 0 < maxCoordinateValuation w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    maxBound_121 D w δ c (hNeInProof 0) hζ hD (mulBoundInProof_349 w δ h2 hap hζ h4) k
  unfold scaledMinorValuationRatio
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : scaledMinorValuationRatio D w δ c k' ≤ maxScaledMinorRatio D w δ c := Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k')
    unfold scaledMinorValuationRatio at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have e3Impl : maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e3Impl]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem iffMapPowPowLtPowLeft {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro hxNImpl
    by_contra minpolyInProof_4
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, hxNImpl]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy minpolyInProof_4) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, hxNImpl] at h
    exact lt_irrefl _ h
  · intro minpolyInProof_4
    by_contra hxNImpl
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, minpolyInProof_4]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx hxNImpl) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, minpolyInProof_4] at h
    exact lt_irrefl _ h

theorem oneStrictBound_129 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (detFinThree_6 q 0)) < maxCoordinateValuation w a) (h1 : w (a (detFinThree_6 q 1)) < maxCoordinateValuation w a) :
    firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 := by
  unfold firstPairValuationRatio
  rw [div_lt_one₀ (valuePos_253 w _ (valueNeZero_371 a hζ ha q 0)), max_lt_iff,
    unfoldOneIdentityEq_2 w a hζ, unfoldOneIdentityEq_2 w a hζ, unfoldLeAntisymmEq_37 w a hζ]
  exact ⟨h0, h1⟩

theorem equivPermEqPow_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (s : Bool) :
    eighthPowerDifference (subMemSubmodule a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, eighthPowerDifference]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, eighthPowerDifference]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem notLeSupMemUniv_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (s : Bool) (hq : ToMultisetCondition D w δ (subMemSubmodule a ζ (2, s))) (k : Fin 4) :
    ¬ (w (equivPermLam k a 0) ≠ maxCoordinateValuation w a ∧ w (equivPermLam k a 2) ≠ maxCoordinateValuation w a) := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨mvPolynomialInProof, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : maxCoordinateValuation w a = w (a mvPolynomialInProof) := hk
  have key : ¬ (w (a 0) ≠ maxCoordinateValuation w a ∧ w (a 2) ≠ maxCoordinateValuation w a) ∧
      ¬ (w (a 1) ≠ maxCoordinateValuation w a ∧ w (a 3) ≠ maxCoordinateValuation w a) := by
    unfold ToMultisetCondition at hq
    split_ifs at hq with hem
    · have hNeInProof : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ firstPairValuationRatio w (subMemSubmodule a ζ c) < 1 :=
        fun c hc h => hc (qIdentity_28 w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact hNeInProof (1, false) (by cases s <;> decide)
          (oneStrictBound_129 w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact hNeInProof (1, true) (by cases s <;> decide)
          (oneStrictBound_129 w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := valuePos_253 w _ (valueNeZero_371 a hζ hs.ne (2, s) 0)
      unfold eighthPowerGapRatio at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), equivPermEqPow_16 a hζ hs s,
        unfoldLeAntisymmEq_37 w a hζ] at hnb
      have hSpanGtDerivation : w (a 1 ^ 8 + a 2 ^ 8) < maxCoordinateValuation w a ^ 8 := by rw [← hs.eq]; exact hnb
      have hMulIdentity_32 := iffMapPowPowLtPowLeft w _ _ _ (hle 0) (hle 3) hnb
      have e12Impl := iffMapPowPowLtPowLeft w _ _ _ (hle 1) (hle 2) hSpanGtDerivation
      have hallImpl : ¬ (w (a 0) ≠ maxCoordinateValuation w a ∧ w (a 1) ≠ maxCoordinateValuation w a ∧ w (a 2) ≠ maxCoordinateValuation w a ∧
          w (a 3) ≠ maxCoordinateValuation w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases mvPolynomialInProof
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact hallImpl ⟨h0, fun h => h2 (e12Impl.mp h), h2, fun h => h0 (hMulIdentity_32.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact hallImpl ⟨fun h => h3 (hMulIdentity_32.mp h), h1, fun h => h1 (e12Impl.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [equivPermLam] using hA, by simpa [equivPermLam] using hB⟩
  · exact key.2 ⟨by simpa [equivPermLam] using hA, by simpa [equivPermLam] using hB⟩
  · exact key.1 ⟨by simpa [equivPermLam, existsFrameFlat] using hB, by simpa [equivPermLam, existsFrameFlat] using hA⟩
  · exact key.2 ⟨by simpa [equivPermLam] using hB, by simpa [equivPermLam] using hA⟩

theorem maxIdentity_73 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem maxIdentity_215 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem maxIdentity_101 (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem maxIdentity_254 {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : logLeNatAbs E ≤ logLeNatAbs c) :
    logLeNatAbs (max x c) = logLeNatAbs (max y c) := by
  have key : ∀ t : Γ, t ≤ E → logLeNatAbs (max t c) = logLeNatAbs c := fun t ht => by
    by_cases ht0Impl : t = 0
    · rw [ht0Impl, max_eq_right zero_le]
    · rw [maxIdentity_21 ht0Impl hc]
      exact max_eq_right (le_trans (negLeNegIffLogLeLogLe ht0Impl ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem powIdentity_694 {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    equivPermLam k a 0 ^ 8 + equivPermLam k a 3 ^ 8 = equivPermLam k a 1 ^ 8 + equivPermLam k a 2 ^ 8 := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
    first | linear_combination heq | linear_combination -heq

theorem valueNeZero_476 {F : Type} [Field F] (a : Fin 4 → F) (hNeInProof : ∀ j, a j ≠ 0)
    (k j : Fin 4) : equivPermLam k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [equivPermLam, existsFrameFlat, hNeInProof]

theorem detFinThreeEq_3 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    evalEqZero_3 ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [evalEqZero_3]

theorem finCasesEq_30 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    equivPermLam k (evalEqZero_3 ζ 1 a) = evalEqZero_3 ζ 1 (equivPermLam (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [equivPermLam, evalEqZero_3, existsFrameFlat]

theorem finCasesEq_22 {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    equivPermLam 0 (evalEqZero_3 ζ 2 a) = evalEqZero_3 ζ 2 (equivPermLam 0 a) ∧
    equivPermLam 1 (evalEqZero_3 ζ 2 a) = ζ • evalEqZero_3 ζ⁻¹ 2 (equivPermLam 3 a) ∧
    equivPermLam 2 (evalEqZero_3 ζ 2 a) = evalEqZero_3 ζ 2 (equivPermLam 2 a) ∧
    equivPermLam 3 (evalEqZero_3 ζ 2 a) = ζ • evalEqZero_3 ζ⁻¹ 2 (equivPermLam 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [equivPermLam, evalEqZero_3, existsFrameFlat, hζ]

theorem cIdentity_59 {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem maxIdentity_85 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ j, c j ≠ 0) :
    max (derivativeInProof_2 D w δ (evalEqZero_3 ζ 1 c)) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) =
      max (derivativeInProof_2 D w δ c) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) := by
  rw [detFinThreeEq_3]
  have hnA := (finCasesDoneEq D w δ c).2.1
  unfold derivativeInProof_2
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, cIdentity_59]
  by_cases h0 : w (c 0) = maxCoordinateValuation w c
  · rw [if_pos h0, if_pos h0, equivPermIdentity_49]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = maxCoordinateValuation w c
    · rw [if_pos h1]
      by_cases h2InProof_4 : w (c 2) = maxCoordinateValuation w c
      · rw [if_pos h2InProof_4]
        have hb := equivPermLeMax_4 hR D w δ h2 hap c heq hNeInProof
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 h2InProof_4
        refine maxIdentity_73 w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg h2InProof_4]
    · rw [if_neg h1, if_pos (leSupMemUnivEq_6 w c heq h0 h1)]

theorem maxIdentity_231 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ maxCoordinateValuation w c ∧ w (c 2) ≠ maxCoordinateValuation w c)) :
    max (derivativeInProof_2 D w δ (evalEqZero_3 (algebraMap K F y) 2 c)) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) =
      max (derivativeInProof_2 D w δ c) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := algebraMapEqMax_2 hR D w δ h2 hap c hNeInProof y hy
  have hb0Impl : evalEqZero_3 (algebraMap K F y) 2 c 0 = c 0 := by simp [evalEqZero_3]
  have hb2 : evalEqZero_3 (algebraMap K F y) 2 c 2 = c 2 := by simp [evalEqZero_3]
  unfold derivativeInProof_2
  rw [hnA, hb0Impl, hb2]
  by_cases h0 : w (c 0) = maxCoordinateValuation w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := equivPermIdentity_27 hR D w δ h2 hap c heq hNeInProof y hy h0
    exact maxIdentity_73 w _ _ _ _ u hu hb
  · have h2InProof_4 : w (c 2) = maxCoordinateValuation w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos h2InProof_4, if_pos h2InProof_4]
    obtain ⟨u, hu, hb⟩ := equivPermIdentity_44 hR D w δ h2 hap c heq hNeInProof y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h2InProof_4
    exact maxIdentity_73 w _ _ _ _ u hu hb

theorem maxIdentity_286 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ maxCoordinateValuation w c ∧ w (c 2) ≠ maxCoordinateValuation w c)) :
    max (derivativeInProof_2 D w δ (algebraMap K F y' • evalEqZero_3 (algebraMap K F y) 2 c))
        (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) =
      max (derivativeInProof_2 D w δ c) (w 2 * max (maxWronskianRatio D w c) (maxScaledMinorRatio D w δ c) ^ 2) := by
  have complexInProof_10 : ∀ j, evalEqZero_3 (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [evalEqZero_3, hNeInProof, hy0]
  have hbeqImpl : evalEqZero_3 (algebraMap K F y) 2 c 0 ^ 8 + evalEqZero_3 (algebraMap K F y) 2 c 3 ^ 8 =
      evalEqZero_3 (algebraMap K F y) 2 c 1 ^ 8 + evalEqZero_3 (algebraMap K F y) 2 c 2 ^ 8 := by
    have hAlgebraMapEqMapPow : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : evalEqZero_3 (algebraMap K F y) 2 c 0 = c 0 := by simp [evalEqZero_3]
    have e1 : evalEqZero_3 (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [evalEqZero_3]
    have e2 : evalEqZero_3 (algebraMap K F y) 2 c 2 = c 2 := by simp [evalEqZero_3]
    have e3Impl : evalEqZero_3 (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [evalEqZero_3]
    rw [e0, e1, e2, e3Impl]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * hAlgebraMapEqMapPow
  have hF := maxIdentity_186 D w δ h2 hap _ complexInProof_10 y' hy' hbeqImpl
  have hle := (algebraMapEqMax_2 hR D w δ h2 hap c hNeInProof y hy).2
  have hF' := maxIdentity_215 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact maxIdentity_231 hR D w δ h2 hap c heq hNeInProof y hy hx

theorem succAboveIdentity_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a e k = e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  unfold deletedCoordinateMinor coordinateWronskian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem subEqMul_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    deletedCoordinateMinor D a b k - deletedCoordinateMinor D a b' k = deletedCoordinateMinor D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [succAboveIdentity_5, succAboveIdentity_5, succAboveIdentity_5]
  unfold coordinateWronskian
  ring

theorem univBound_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (deletedCoordinateMinor D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
  rw [succAboveIdentity_5]
  have hp : ∀ i j, w (coordinateWronskian D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * coordinateWronskian D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem maxIdentity_163 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem maxIdentity_197 (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem maxIdentity_152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : maxCoordinateValuation w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (scaledMinorValuationRatio D w δ' a k) (maxWronskianRatio D w a) = max (scaledMinorValuationRatio D w δ a k) (maxWronskianRatio D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ maxCoordinateValuation w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * maxCoordinateValuation w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = maxCoordinateValuation w a := one_mul _
  have hb : w (scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    have e1 : scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k =
        4 * deletedCoordinateMinor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold scaledDifferentialMinor
      rw [← subEqMul_8 D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 =
        maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
      unfold maxWronskianRatio
      rw [show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (deletedCoordinateMinor D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (maxCoordinateValuation w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) :=
        mul_le_mul' h4 (univBound_16 D w a _ _ he k)
      _ = _ := one_mul _
  have hc := maxIdentity_163 w _ _ _ hb
  have hN : maxCoordinateValuation w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold scaledMinorValuationRatio
  calc max (w (scaledDifferentialMinor D δ' a k) / maxCoordinateValuation w a ^ 3) (maxWronskianRatio D w a) =
        max (w (scaledDifferentialMinor D δ' a k) / maxCoordinateValuation w a ^ 3) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 / maxCoordinateValuation w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (scaledDifferentialMinor D δ' a k)) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) / maxCoordinateValuation w a ^ 3 :=
        (maxIdentity_197 _ _ _).symm
    _ = max (w (scaledDifferentialMinor D δ a k)) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) / maxCoordinateValuation w a ^ 3 := by rw [hc]
    _ = max (w (scaledDifferentialMinor D δ a k) / maxCoordinateValuation w a ^ 3) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 / maxCoordinateValuation w a ^ 3) :=
        maxIdentity_197 _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem maxIdentity_294 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (d : S.Dir) :
    logLeNatAbs (max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a)) =
      logLeNatAbs (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a)) := by
  have hw : ∀ g, AtTopCondition (S.w d g) (S.finsuppStrictBound g) := fun g => mapEqZeroSize S d g
  have s1 := (detFinThree_5 D hw a).max (detFinThree_2 D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.finsuppStrictBound.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h
    have h0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) a k) (maxWronskianRatio D S.finsuppStrictBound a) =
      max (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a k) (maxWronskianRatio D S.finsuppStrictBound a) := fun k =>
    maxIdentity_152 D S.finsuppStrictBound S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold maxScaledMinorRatio
  rw [max_comm, max_comm (maxWronskianRatio D S.finsuppStrictBound a)]
  exact maxIdentity_101 _ _ id Function.bijective_id _ key

theorem maxIdentity_184 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s)))
    (nd : ¬ DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s))) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, false))) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) a) (S.finsuppStrictBound 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have hDetFinThree_44 := S.ap d
  have heq := hs.eq
  have hNeInProof := hs.ne
  have hz0Impl : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (maxWronskianRatio D (S.w d) (equivPermLam k a)) (maxScaledMinorRatio D (S.w d) (S.δ d) (equivPermLam k a)) ^ 2
      = S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (finCasesDoneEq D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : subMemSubmodule a (algebraMap K F z) (i, false) = evalEqZero_3 (algebraMap K F z) i a := by
    simp [subMemSubmodule, resultantIffRoots]
  have key : max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2) =
      max (univSup_4 D (S.w d) (S.δ d) a)
      (S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2) := by
    unfold univSup_4
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine maxIdentity_101 _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k (evalEqZero_3 (algebraMap K F z) 1 a))) _ =
        max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam (![0, 2, 1, 3] k) a)) _
      rw [finCasesEq_30, ← hG (![0, 2, 1, 3] k)]
      exact maxIdentity_85 hR D _ _ h2InProof_3 hDetFinThree_44 _ _ (powIdentity_694 a heq _)
        (valueNeZero_476 a hNeInProof _)
    · have hx : ∀ k, ¬ (S.w d (equivPermLam k a 0) ≠ maxCoordinateValuation (S.w d) (equivPermLam k a) ∧
          S.w d (equivPermLam k a 2) ≠ maxCoordinateValuation (S.w d) (equivPermLam k a)) := fun k => by
        rw [((finCasesDoneEq D (S.w d) (S.δ d) a).1 k).1]
        exact notLeSupMemUniv_2 (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨mvPolynomialInProof, k1Impl, k2Impl, k3⟩ := finCasesEq_22 _ hz0Impl a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have hPowEqInvPow_3 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have algebraMapIdentity_6 := fun k => powIdentity_694 a heq k
      have mulIdentity_16 := fun k => valueNeZero_476 a hNeInProof k
      refine maxIdentity_101 _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 0 a)) _
        rw [mvPolynomialInProof, ← hG 0]
        exact maxIdentity_231 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 0) (mulIdentity_16 0) z hz (hx 0)
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 3 a)) _
        rw [k1Impl, hzi, ← hG 3]
        exact maxIdentity_286 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 3) (mulIdentity_16 3) z⁻¹ z hPowEqInvPow_3 hz (hx 3)
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 a)) _
        rw [k2Impl, ← hG 2]
        exact maxIdentity_231 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 2) (mulIdentity_16 2) z hz (hx 2)
      · show max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 3 (evalEqZero_3 (algebraMap K F z) 2 a))) _ =
          max (derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 1 a)) _
        rw [k3, hzi, ← hG 1]
        exact maxIdentity_286 hR D _ _ h2InProof_3 hDetFinThree_44 _ (algebraMapIdentity_6 1) (mulIdentity_16 1) z⁻¹ z hPowEqInvPow_3 hz (hx 1)
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr two_ne_zero
  have hc : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero memComplSingletonIff hB.1
  refine maxIdentity_254 key hc ?_
  have hM0Impl : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (valueNeZero_477 S.finsuppStrictBound a hs)) (le_max_left _ _))
  have hMdImpl : max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (valueNeZero_477 (S.w d) a hs)) (le_max_left _ _))
  have x0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have hMaxEqBy_48 : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have hPowEqMul_11 : ∀ t : Γ, t ≠ 0 → logLeNatAbs (t ^ 2) = 2 * logLeNatAbs t := fun t ht => by
    rw [pow_two, mulBoundInProof_5 ht ht]; ring
  rw [twoNeZeroSizeEq S d, mulBoundInProof_5 memComplSingletonIff (pow_ne_zero 2 hMdImpl), mulBoundInProof_5 memComplSingletonIff hB.1, hPowEqMul_11 _ hMdImpl,
    maxIdentity_294 S a hs d, ← hPowEqMul_11 _ hM0Impl]
  linarith [negLeNegIffLogLeLogLe (pow_ne_zero 2 hM0Impl) hMaxEqBy_48]

theorem maxIdentity_141 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have eD := ((carrierInProof_16 (i, s)).2 hq).2.1
  have hb0Impl := valueNeZero_371 a hζ hs.ne (i, s) 0
  have hem := oneBound_258 S.finsuppStrictBound _ hb0Impl
  by_cases M0 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
  · have submoduleEqM : (i, s) = M0.choose := qEqC S a hζ hs d _ _ M0.choose_spec hq
    have hc : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 := submoduleEqM ▸ M0.choose_spec
    have x0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a)
          (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold xi2; rw [dif_neg h0, dif_pos M0, ← submoduleEqM]
    have nR : ¬ ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold ToMultisetCondition at nR
    rw [if_pos hc, unfoldOneIdentityEq D S.finsuppStrictBound a hζ hD] at nR
    have hlowImpl : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) <
          firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4
            = ((firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4
            = firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 2 *
              (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := notAlgebraMap_4 hC hT S a z X hz hs d (i, s) hq hlowImpl
    have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) := by
      unfold padicIntIffValuation; rw [dif_neg h0, dif_pos M0, ← submoduleEqM]
    rw [eD, nonnegativeIdentity_6, if_neg nd, e0]
    exact maxIdentity_188 hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
      unfold xi2; rw [dif_neg h0, dif_neg M0]
    have hlowImpl : (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤
        xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound a) ^ 4 ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := notAlgebraMap_4 hC hT S a z X hz hs d (i, s) hq hlowImpl
    have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
      unfold padicIntIffValuation; rw [dif_neg h0, dif_neg M0]
    have B := maxIdentity_188 hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [aIdentity_140] at B
    rw [eD, nonnegativeIdentity_6, if_neg nd, e0, univSupIdentity_11 D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [aIdentity_140]
    · exact maxIdentity_184 hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem univEqMax_9 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem maxLeftCommEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w ![c 0, c 2, c 1, c 3] = maxCoordinateValuation w c := by
  simp only [maxCoordinateValuation, univEqMax_9]
  simp
  rw [max_left_comm (w (c 2))]

theorem finCasesAcRflEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    maxCoordinateValuation w (equivPermLam k c) = maxCoordinateValuation w c := by
  fin_cases k <;> simp [equivPermLam, existsFrameFlat, maxCoordinateValuation, univEqMax_9] <;> ac_rfl

theorem equivPermIdentity_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : equivPerm_6 D δ ![c 0, c 2, c 1, c 3] = equivPerm_6 D δ c := by
  simp only [equivPerm_6, scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivativeIdentity_51 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = maxCoordinateValuation w c ↔ w (c 2) ≠ maxCoordinateValuation w c) :
    derivativeInProof_2 D w δ ![c 0, c 2, c 1, c 3] = derivativeInProof_2 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold derivativeInProof_2
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have x2Impl : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, maxLeftCommEq, equivPermIdentity_28, x0, x2Impl]
  by_cases h0 : w (c 0) = maxCoordinateValuation w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = maxCoordinateValuation w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = maxCoordinateValuation w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem univSupIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = maxCoordinateValuation w a ↔ w (a 2) ≠ maxCoordinateValuation w a)
    (hAddNeZero_2 : w (a 0) = maxCoordinateValuation w a ↔ w (a 3) ≠ maxCoordinateValuation w a) :
    univSup_4 D w δ ![a 0, a 2, a 1, a 3] = univSup_4 D w δ a := by
  have equivPerm : ∀ k k' : Fin 4, equivPermLam k ![a 0, a 2, a 1, a 3] = equivPermLam k' a →
      derivativeInProof_2 D w δ (equivPermLam k ![a 0, a 2, a 1, a 3]) = derivativeInProof_2 D w δ (equivPermLam k' a) := by
    intro k k' e; rw [e]
  have e0 : equivPermLam 0 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 0 a) 0, (equivPermLam 0 a) 2, (equivPermLam 0 a) 1,
      (equivPermLam 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : equivPermLam 1 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 2 a) 0, (equivPermLam 2 a) 2, (equivPermLam 2 a) 1,
      (equivPermLam 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : equivPermLam 2 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 1 a) 0, (equivPermLam 1 a) 2, (equivPermLam 1 a) 1,
      (equivPermLam 1 a) 3] := by funext i; fin_cases i <;> rfl
  have e3Impl : equivPermLam 3 ![a 0, a 2, a 1, a 3] = ![(equivPermLam 3 a) 0, (equivPermLam 3 a) 2, (equivPermLam 3 a) 1,
      (equivPermLam 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (equivPermLam k a 1) = maxCoordinateValuation w (equivPermLam k a) ↔ w (equivPermLam k a 2) ≠ maxCoordinateValuation w (equivPermLam k a)) := by
    intro k
    rw [finCasesAcRflEq]
    fin_cases k <;> simp only [equivPermLam, existsFrameFlat] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact hAddNeZero_2
    · constructor
      · intro e e'; exact (hAddNeZero_2.mp e') e
      · intro e; by_contra e'; exact e (hAddNeZero_2.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold univSup_4
  rw [univEqMax_9, univEqMax_9, e0, e1, e2, e3Impl, derivativeIdentity_51 D w δ _ (g 0),
    derivativeIdentity_51 D w δ _ (g 2), derivativeIdentity_51 D w δ _ (g 1),
    derivativeIdentity_51 D w δ _ (g 3)]
  rw [max_left_comm (derivativeInProof_2 D w δ (equivPermLam 2 a))]

theorem jDistinct_3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = maxCoordinateValuation w a) :
    ∃ j, j ≠ k ∧ w (a j) = maxCoordinateValuation w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < maxCoordinateValuation w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < maxCoordinateValuation w a ^ 8 → w y < maxCoordinateValuation w a ^ 8 → w t < maxCoordinateValuation w a ^ 8 →
      w (x + y - t) < maxCoordinateValuation w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have hKEqFinCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hKEqFinCases with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem existsMemEqSupUnivEq_5 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (existsDenCast : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < maxCoordinateValuation w a) :
    w (a k) = maxCoordinateValuation w a ∧ w (a l) = maxCoordinateValuation w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = maxCoordinateValuation w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := jDistinct_3 w a heq t ht'
  have mem : ∀ m, w (a m) = maxCoordinateValuation w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem ltOfLtOfLeZeroLtIffLt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : firstPairValuationRatio w b < 1) : w (b 0) < maxCoordinateValuation w b ∧ w (b 1) < maxCoordinateValuation w b := by
  have h0 : 0 < maxCoordinateValuation w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [firstPairValuationRatio, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem univSupIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : SubMatrixRelEqCases D a) (s : Bool)
    (hq : firstPairValuationRatio w (subMemSubmodule a ζ (1, s)) < 1) :
    univSup_4 D w δ (subMemSubmodule a ζ (1, false)) = univSup_4 D w δ a := by
  have hc : subMemSubmodule a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := ltOfLtOfLeZeroLtIffLt w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [maxLeftCommEq] at p0 p2
    have hValueNeZero_39 : w (a 0) < maxCoordinateValuation w a := p0
    have p2' : w (a 2) < maxCoordinateValuation w a := p2
    obtain ⟨b1Impl, b3Impl⟩ := existsMemEqSupUnivEq_5 w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact hValueNeZero_39
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact univSupIdentity_14 D w δ a ⟨fun _ => p2'.ne, fun _ => b1Impl⟩
      ⟨fun e => absurd e hValueNeZero_39.ne, fun e => absurd b3Impl e⟩
  · have hc' : subMemSubmodule a ζ (1, true) = existsFrameFlat ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : maxCoordinateValuation w (existsFrameFlat ![a 0, a 2, a 1, a 3]) = maxCoordinateValuation w a := by
      rw [show existsFrameFlat ![a 0, a 2, a 1, a 3] = equivPermLam 2 ![a 0, a 2, a 1, a 3] from rfl,
        finCasesAcRflEq, maxLeftCommEq]
    obtain ⟨p1, p3Impl⟩ := ltOfLtOfLeZeroLtIffLt w (existsFrameFlat ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 p3Impl
    have p1' : w (a 1) < maxCoordinateValuation w a := p1
    have hMvPolynomialIdentity_43 : w (a 3) < maxCoordinateValuation w a := p3Impl
    obtain ⟨b0Impl, b2Impl⟩ := existsMemEqSupUnivEq_5 w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact hMvPolynomialIdentity_43)
    exact univSupIdentity_14 D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd b2Impl e⟩
      ⟨fun _ => hMvPolynomialIdentity_43.ne, fun _ => b0Impl⟩

theorem maxIdentity_181 (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, logLeNatAbs (max (u k) c) = logLeNatAbs (max (v k) c)) :
    logLeNatAbs (max (Finset.univ.sup u) c) = logLeNatAbs (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (maxIff.mp e).2
  have f : ∀ x y : Γ, logLeNatAbs (max (max x y) c) = max (logLeNatAbs (max x c)) (logLeNatAbs (max y c)) := fun x y => by
    rw [← maxIdentity_21 (ne x) (ne y), max_max_max_comm, max_self]
  rw [univEqMax_9, univEqMax_9, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem oneBound_292 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem powLeOne_16 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact oneBound_292 w c

theorem oneIdentity_393 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem subLtOne_36 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := oneIdentity_393 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := powLeOne_16 w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have h8Impl : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h8Impl

theorem powBoundInProof_1441 (hR : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := oneIdentity_393 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (subLtOne_36 w h2 hζ)
  have h8Impl : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [h8Impl] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have hr2Impl : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le hr2Impl ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have haddImpl := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp haddImpl
  rw [add_neg_cancel, h0, w.map_neg, max_self] at haddImpl
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact haddImpl) hp
  have hRootNeValuation : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have he2Impl : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self hRootNeValuation, mul_one]
  have ofMulPow_2 : (2 : F) ≠ 0 := fun e => hRootNeValuation (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ ofMulPow_2
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE he2Impl

theorem powEqMul_45 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, ofLexIdentity_13]
    simp
  | succ n ih =>
    rw [pow_succ, mulBoundInProof_5 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem maxDistinct_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * logLeNatAbs (max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a)) ≤ logLeNatAbs X := by
  have hw : ∀ g, AtTopCondition (S.w d g) (S.finsuppStrictBound g) := mapEqZeroSize S d
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    have h' : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    unfold maxWronskianRatio
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.atTopAlgebraMap 0 1 (by decide)) (le_antisymm h zero_le)
  have h8Impl : S.finsuppStrictBound 8 ≤ 1 := by
    have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) a k ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    intro k
    have hH := subLePow_10 S d a k
    have h1 : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) a k) ≤
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      have e : scaledDifferentialMinor D (S.δ d) a k = (scaledDifferentialMinor D (S.δ d) a k - scaledDifferentialMinor D S.δ0 a k) + scaledDifferentialMinor D S.δ0 a k := by ring
      rw [e]
      refine (S.finsuppStrictBound.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound a ≤ 1 * maxWronskianRatio D S.finsuppStrictBound a := mul_le_mul_left h8Impl _
          _ = maxWronskianRatio D S.finsuppStrictBound a := one_mul _
          _ ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := le_max_left _ _
      · have h3 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a k * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
          rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [scaledMinorValuationRatio, div_eq_mul_inv]
    calc S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) a k) * (maxCoordinateValuation S.finsuppStrictBound a ^ 3)⁻¹ ≤
        max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) * maxCoordinateValuation S.finsuppStrictBound a ^ 3 * (maxCoordinateValuation S.finsuppStrictBound a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have mvPolynomialInProof_1025 : AtTopCondition (max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a))
      (max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a)) :=
    (detFinThree_5 D hw a).max (detFinThree_2 D hw (S.δ d) a)
  have hM' : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a) ≠ 0 := fun e => hep (maxIff.mp e).1
  have hle : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) a) ≤ max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt mvPolynomialInProof_1025.1.mp hM', ?_⟩
  rw [mvPolynomialInProof_1025.2]
  have l1 := negLeNegIffLogLeLogLe hM' hle
  have hM0Impl : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≠ 0 := fun e => hep (maxIff.mp e).1
  have hx : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    rw [xi2, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have l2Impl := negLeNegIffLogLeLogLe (pow_ne_zero 4 hM0Impl) (hx ▸ hB.2.2.1)
  rw [powEqMul_45 hM0Impl, powEqMul_45 hB.1] at l2Impl
  push_cast at l2Impl
  linarith

theorem univIdentity_65 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem addIdentity_1049 {F : Type} (c : Fin 4 → F) : existsFrameFlat c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem addIdentity_1037 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : scaledDifferentialMinor D δ (existsFrameFlat c) k = scaledDifferentialMinor D δ c (k + 2) := by
  unfold scaledDifferentialMinor
  congr 1
  fin_cases k <;> simp only [deletedCoordinateMinor, Matrix.det_fin_three] <;>
    simp [existsFrameFlat, Fin.succAbove] <;> ring

theorem addIdentity_1213 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    equivPermLam k (existsFrameFlat c) = equivPermLam (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem univSupIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ (existsFrameFlat c) = maxScaledMinorRatio D w δ c ∧
      univSup_4 D w δ (existsFrameFlat c) = univSup_4 D w δ c := by
  have hA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := finCasesAcRflEq w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold maxWronskianRatio
    rw [hA, addIdentity_1049]
    exact congrArg (· / maxCoordinateValuation w c ^ 2) (univIdentity_65
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)))
  · have hm : scaledMinorValuationRatio D w δ (existsFrameFlat c) = fun k => scaledMinorValuationRatio D w δ c (k + 2) := by
      funext k; simp only [scaledMinorValuationRatio, hA, addIdentity_1037]
    unfold maxScaledMinorRatio
    rw [hm]
    exact univIdentity_65 (Equiv.addRight (2 : Fin 4)) (scaledMinorValuationRatio D w δ c)
  · unfold univSup_4
    simp only [addIdentity_1213]
    exact univIdentity_65 (Equiv.addRight (2 : Fin 4)) (fun k => derivativeInProof_2 D w δ (equivPermLam k c))

theorem powIdentity_1010 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (aevalMvPolynomial_21 : D ζ = 0) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 0 + ζ ^ 2 * (scaledDifferentialMinor D δ a 0 + ζ ^ 4 * (a 3 * coordinateWronskian D a 1 2 + a 1 * coordinateWronskian D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * coordinateWronskian D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * coordinateWronskian D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * coordinateWronskian D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * coordinateWronskian D a 2 3 ∧
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 1 + ζ * (scaledDifferentialMinor D δ a 3 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * coordinateWronskian D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * coordinateWronskian D a 0 2 ∧
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * coordinateWronskian D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * coordinateWronskian D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * coordinateWronskian D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * coordinateWronskian D a 0 1 ∧
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * coordinateWronskian D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * coordinateWronskian D a 0 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, evalEqZero_3]
  simp [Fin.succAbove, aevalMvPolynomial_21]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem powBoundInProof_1273 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (hNeInProof : ∀ i, a i ≠ 0) :
    w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 0 + ζ ^ 2 * (scaledDifferentialMinor D δ a 0 + ζ ^ 4 * (a 3 * coordinateWronskian D a 1 2 + a 1 * coordinateWronskian D a 2 3)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ∧
      w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 1 + ζ * (scaledDifferentialMinor D δ a 3 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 2)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ∧
      w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ∧
      w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2)))
        ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by
  have hnA : maxCoordinateValuation w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := fun i j => by
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h8Impl (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h8Impl (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * maxCoordinateValuation w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * maxCoordinateValuation w a := fun i => by
    rw [map_mul]; exact mul_le_mul' detFinThree_18 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * maxCoordinateValuation w a →
      w (c * x * coordinateWronskian D a i j) ≤ w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (hplImpl i j)).trans (le_of_eq ?_)
    rw [one_mul, show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have injInd : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have w1Impl : w (1 : F) ≤ 1 := by rw [map_one]
  have hValuationIdentity_102 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, e3Impl⟩ := powIdentity_1010 D δ ζ aevalMvPolynomial_21 a
  rw [e0, e1, e2, e3Impl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ injInd (hη 3))
      (term _ _ _ _ injInd (hη 1))) (term _ _ _ _ injInd (hE 3))) (term _ _ _ _ injInd (hE 1))
  · exact w.map_add_le (term _ _ _ _ w1Impl (hη 1)) (term _ _ _ _ w1Impl (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ injInd (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ injInd (hE 3))
  · exact w.map_add_le (term _ _ _ _ hValuationIdentity_102 (hη 3)) (term _ _ _ _ hValuationIdentity_102 (hE 3))

theorem oneIdentity_433 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem maxIdentity_139 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem mulIdentity_1558 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, evalEqZero_3]
  ring

theorem matrixDetFinThreeEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaledDifferentialMinor D δ ![a 2, a 3, a 0, a 1] 0 = scaledDifferentialMinor D δ a 2 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem maxIdentity_190 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 2 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 2 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have hz := oneIdentity_433 w ζ hζ
  have hz4Impl : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : evalEqZero_3 ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    rw [hb]; simp only [maxCoordinateValuation, univEqMax_9]; simp [hz]; ac_rfl
  obtain ⟨analyticAtInProof, expLeNorm⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at analyticAtInProof expLeNorm
  have hValueNeZero_32 : w (a 0) < maxCoordinateValuation w a := analyticAtInProof
  have hAbsLeIdentity_2 : w (a 3) < maxCoordinateValuation w a := by
    have e : w ((evalEqZero_3 ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at expLeNorm
  obtain ⟨e1, e2⟩ := existsMemEqSupUnivEq_5 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact hValueNeZero_32
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hAbsLeIdentity_2)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : equivPermLam 2 (evalEqZero_3 ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : equivPermLam 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : maxCoordinateValuation w (equivPermLam 2 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a := by rw [finCasesAcRflEq, hnb]
  have hAlgebraMapIdentity_26 : maxCoordinateValuation w (equivPermLam 2 a) = maxCoordinateValuation w a := finCasesAcRflEq w a 2
  have hu1 : derivativeInProof_2 D w δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a))) := by
    unfold derivativeInProof_2; rw [hnc, if_pos]; rw [hc]; exact e2
  have hPlaceIdentity_3 : derivativeInProof_2 D w δ (equivPermLam 2 a) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 a)) := by
    unfold derivativeInProof_2; rw [hAlgebraMapIdentity_26, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := fun i j => by
    unfold maxWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (scaledDifferentialMinor D δ a k) ≤ maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 := fun k => by
    have h1 : scaledMinorValuationRatio D w δ a k ≤ maxScaledMinorRatio D w δ a := Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)
    calc w (scaledDifferentialMinor D δ a k) = scaledMinorValuationRatio D w δ a k * maxCoordinateValuation w a ^ 3 := by
          rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * maxCoordinateValuation w a ^ 3 := ⟨_, rfl⟩
  have monicInProof_33 : w (scaledDifferentialMinor D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have inlInProof_58 : ∀ i j l, w (a i * coordinateWronskian D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (coordinateWronskian D a j l) ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := mul_le_mul' (ha i) (hplImpl j l)
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
          rw [show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a * maxCoordinateValuation w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, frameInProof_9, -⟩ := powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = scaledDifferentialMinor D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at frameInProof_9
  rw [← hm] at monicInProof_33
  have logSc : w e ≤ w 2 * G := frameInProof_9.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have hMulLeOfLeOneLeftIdentity_3 : w e ≤ G := logSc.trans (mul_le_of_le_one_left' h2.le)
  have hGLeLam : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (inlInProof_58 1 0 3) (inlInProof_58 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w monicInProof_33 (by rw [map_mul, hz4Impl, one_mul]; exact hGLeLam)
  have hNatDegreeLeAdd_2 : a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1 = a 0 * coordinateWronskian D a 1 3 := by simp only [coordinateWronskian]; ring
  have hp1 : coordinateWronskian D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * coordinateWronskian D a 1 3 := by
    simp [coordinateWronskian, aevalMvPolynomial_21]; ring
  have hp2 : coordinateWronskian D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * coordinateWronskian D a 0 3 := by
    simp [coordinateWronskian, aevalMvPolynomial_21]; ring
  have hp3 : coordinateWronskian D ![a 2, a 3, a 0, a 1] 1 3 = -coordinateWronskian D a 1 3 := by simp [coordinateWronskian]
  have hPowEqZeroLe : coordinateWronskian D ![a 2, a 3, a 0, a 1] 2 3 = coordinateWronskian D a 0 1 := by simp [coordinateWronskian]
  have hb2 : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * coordinateWronskian D a 1 3) * (ζ * coordinateWronskian D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold equivPerm_6; rw [mulIdentity_1558, hb2, hp1, hp2]; rfl
  have hA2 : equivPerm_6 D δ (equivPermLam 2 a) =
      (m ^ 2 + a 3 * a 0 * (-coordinateWronskian D a 1 3) * coordinateWronskian D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold equivPerm_6; rw [matrixDetFinThreeEq_4, ← hm, hp3, hPowEqZeroLe]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * coordinateWronskian D a 1 3) +
      ζ ^ 4 * ((a 0 * coordinateWronskian D a 1 3) * (a 3 * coordinateWronskian D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) - ζ ^ 4 * equivPerm_6 D δ (equivPermLam 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1) +
      ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)) * hNatDegreeLeAdd_2
  have hGT : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' monicInProof_33 (inlInProof_58 0 1 3)
      · rw [map_mul, hz4Impl, one_mul, map_mul]; exact mul_le_mul' (inlInProof_58 0 1 3) (inlInProof_58 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX hMulLeOfLeOneLeftIdentity_3
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' logSc hMulLeOfLeOneLeftIdentity_3
  have hkeyImpl : maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) - ζ ^ 4 * equivPerm_6 D δ (equivPermLam 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < maxCoordinateValuation w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 inlInr)
    rw [← mul_le_mul_iff_left₀ pos]
    calc maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 2 (evalEqZero_3 ζ 2 a)) - ζ ^ 4 * equivPerm_6 D δ (equivPermLam 2 a)) * maxCoordinateValuation w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a ^ 6 * maxCoordinateValuation w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := hGT
      _ = w 2 * M ^ 2 * maxCoordinateValuation w a ^ 6 := by
          rw [hG, pow_two, show maxCoordinateValuation w a ^ 6 = maxCoordinateValuation w a ^ 3 * maxCoordinateValuation w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, hPlaceIdentity_3, ← hM, maxIdentity_139 w _ _ _ _ _ hz4Impl hkeyImpl]

theorem oneIdentity_403 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem maxIdentity_200 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem matrixDetFinThreeEq_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 3 b) 0 = -scaledDifferentialMinor D δ b 3 ∧ scaledDifferentialMinor D δ (equivPermLam 1 b) 0 = -scaledDifferentialMinor D δ b 1 := by
  constructor <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, Fin.succAbove] <;> ring

theorem equivPermEqPow_9 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ^ 2 -
        2 * (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) *
          (ζ * scaledDifferentialMinor D δ a 1 + ζ ^ 5 * (a 3 * coordinateWronskian D a 0 2)) +
        2 * ζ ^ 2 * scaledDifferentialMinor D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaledDifferentialMinor D δ a 1 * (a 3 * coordinateWronskian D a 0 2) := by
  obtain ⟨h3, -⟩ := matrixDetFinThreeEq_13 D δ (evalEqZero_3 ζ 2 a)
  obtain ⟨-, h1⟩ := matrixDetFinThreeEq_13 D δ a
  have e1 : equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * coordinateWronskian D a 0 2 * coordinateWronskian D a 0 3) := by
    rw [equivPerm_6, h3]
    have c0 : equivPermLam 3 (evalEqZero_3 ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : equivPermLam 3 (evalEqZero_3 ζ 2 a) 1 = a 2 := rfl
    have c2 : equivPermLam 3 (evalEqZero_3 ζ 2 a) 2 = ζ * a 3 := rfl
    have c3Impl : equivPermLam 3 (evalEqZero_3 ζ 2 a) 3 = a 0 := rfl
    simp only [coordinateWronskian, c0, c1, c2, c3Impl, Derivation.leibniz, aevalMvPolynomial_21, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : equivPerm_6 D δ (equivPermLam 1 a) * a 1 ^ 7 =
      scaledDifferentialMinor D δ a 1 ^ 2 - a 0 * a 3 * coordinateWronskian D a 0 2 * coordinateWronskian D a 2 3 := by
    rw [equivPerm_6, h1]
    have c0 : equivPermLam 1 a 0 = a 1 := rfl
    have c1 : equivPermLam 1 a 1 = a 0 := rfl
    have c2 : equivPermLam 1 a 2 = a 3 := rfl
    have c3Impl : equivPermLam 1 a 3 = a 2 := rfl
    simp only [coordinateWronskian, c0, c1, c2, c3Impl]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [coordinateWronskian] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - scaledDifferentialMinor D δ a 1 ^ 2)) * hζ

theorem maxIdentity_282 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 3 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 1 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have hNeInProof := hs.ne
  have oneIdentity_122 := oneIdentity_403 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at oneIdentity_122; exact zero_ne_one oneIdentity_122
  have hpos : 0 < maxCoordinateValuation w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : maxCoordinateValuation w a ≠ 0 := hpos.ne'
  have hDetFinThree_7 : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    simp only [maxCoordinateValuation, univEqMax_9]
    simp [evalEqZero_3, oneIdentity_122]
    ac_rfl
  obtain ⟨p0, p1⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hNeInProof 0) hq
  rw [hDetFinThree_7] at p0 p1
  have hValueNeZero_39 : w (a 0) < maxCoordinateValuation w a := p0
  have hMvPolynomialIdentity_43 : w (a 3) < maxCoordinateValuation w a := by
    have e : evalEqZero_3 ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, oneIdentity_122, one_mul] at p1
  obtain ⟨b1Impl, -⟩ := existsMemEqSupUnivEq_5 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact hValueNeZero_39
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hMvPolynomialIdentity_43)
  have c0 : w (equivPermLam 3 (evalEqZero_3 ζ 2 a) 0) = maxCoordinateValuation w a := by
    show w (ζ * a 1) = maxCoordinateValuation w a
    rw [map_mul, oneIdentity_122, one_mul, b1Impl]
  have n1 : derivativeInProof_2 D w δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a))) := by
    rw [derivativeInProof_2, finCasesAcRflEq, hDetFinThree_7, if_pos c0]
  have n2Impl : derivativeInProof_2 D w δ (equivPermLam 1 a) = maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 1 a)) := by
    rw [derivativeInProof_2, finCasesAcRflEq, if_pos (show w (equivPermLam 1 a 0) = maxCoordinateValuation w a from b1Impl)]
  rw [n1, n2Impl]
  congr 1
  set M := max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) with hM
  have hm : w (scaledDifferentialMinor D δ a 1) ≤ M * maxCoordinateValuation w a ^ 3 := by
    calc w (scaledDifferentialMinor D δ a 1) = scaledMinorValuationRatio D w δ a 1 * maxCoordinateValuation w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * maxCoordinateValuation w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := scaledMinorValuationRatio D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * coordinateWronskian D a 0 2) ≤ M * maxCoordinateValuation w a ^ 3 := by
    have hplImpl : w (coordinateWronskian D a 0 2) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * coordinateWronskian D a 0 2) = w (a 3) * w (coordinateWronskian D a 0 2) := map_mul _ _ _
      _ ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) hplImpl
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
          rw [show maxCoordinateValuation w a ^ 3 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * maxCoordinateValuation w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * maxCoordinateValuation w a ^ 3 with hQ
  have hE : w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ≤
      w 2 * Q :=
    (powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hNeInProof).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hGt_9 : w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * scaledDifferentialMinor D δ a 1 + ζ ^ 5 * (a 3 * coordinateWronskian D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, oneIdentity_122, one_mul]; exact hm)
      (by rw [map_mul, map_pow, oneIdentity_122, one_pow, one_mul]; exact hp)
  have hR : w ((scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ^ 2 -
        2 * (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) *
          (ζ * scaledDifferentialMinor D δ a 1 + ζ ^ 5 * (a 3 * coordinateWronskian D a 0 2)) +
        2 * ζ ^ 2 * scaledDifferentialMinor D δ a 1 ^ 2 + 2 * ζ ^ 6 * scaledDifferentialMinor D δ a 1 * (a 3 * coordinateWronskian D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE hGt_9
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hGt_9) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, oneIdentity_122, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, oneIdentity_122, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) * maxCoordinateValuation w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (equivPermEqPow_9 D δ ζ hζ aevalMvPolynomial_21 a (hNeInProof 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, oneIdentity_122, one_pow, one_mul, b1Impl] at e
    rw [e]
    exact hR
  have key : maxCoordinateValuation w a * w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := maxCoordinateValuation w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (equivPerm_6 D δ (equivPermLam 3 (evalEqZero_3 ζ 2 a)) - ζ ^ 3 * equivPerm_6 D δ (equivPermLam 1 a)) * maxCoordinateValuation w a ^ 7 := by
          rw [show maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a * maxCoordinateValuation w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * maxCoordinateValuation w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [maxIdentity_200 w _ _ _ _ key, map_mul, map_pow, oneIdentity_122, one_pow, one_mul]

theorem powIdentity_772 {F : Type} [Field F] (x0 x1 x2Impl powBoundInProof_2 z hMulIdentity_33 detFinThree_40 hMulEqBy_41 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (hp : x0 * hMulIdentity_33 - x1 * detFinThree_40 + powBoundInProof_2 * hMulEqBy_41 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * detFinThree_40 - powBoundInProof_2 * hMulEqBy_41))) ^ 2 +
        -(z ^ 2 * hMulIdentity_33) * (x2Impl ^ 8 * (z * x1) * (z * detFinThree_40) +
          (x0 ^ 8 - (z * powBoundInProof_2) ^ 8) * x0 * -(z ^ 2 * hMulIdentity_33)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + hMulIdentity_33 * (x2Impl ^ 8 * powBoundInProof_2 * hMulEqBy_41 + (x0 ^ 8 - x1 ^ 8) * x0 * hMulIdentity_33)) =
    2 * (x0 ^ 8 * m * hMulIdentity_33 - z ^ 4 * x1 * x2Impl ^ 8 * hMulIdentity_33 * detFinThree_40 + z ^ 4 * x0 * powBoundInProof_2 ^ 8 * hMulIdentity_33 ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * hMulIdentity_33)) := by
  linear_combination
    (x0 * (hMulEqBy_41 ^ 2 * x0 ^ 6 * powBoundInProof_2 ^ 2 * z ^ 4 - 2 * hMulEqBy_41 * detFinThree_40 * x0 ^ 6 * x1 * powBoundInProof_2 * z ^ 4 +
      2 * hMulEqBy_41 * m * x0 ^ 6 * powBoundInProof_2 + detFinThree_40 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * detFinThree_40 * m * x0 ^ 6 * x1 -
      hMulIdentity_33 ^ 2 * powBoundInProof_2 ^ 8 * z ^ 4)) * hz +
    (-(hMulIdentity_33 ^ 2 * x0 * z ^ 4)) * heq +
    (-(hMulEqBy_41 * x0 ^ 7 * powBoundInProof_2 * z ^ 4) + detFinThree_40 * x0 ^ 7 * x1 * z ^ 4 + hMulIdentity_33 * x0 ^ 8 * z ^ 4 -
      hMulIdentity_33 * x2Impl ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem maxIdentity_126 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem oneIdentity_435 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem maxIdentity_240 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 0 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 0 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have hwz := oneIdentity_435 w ζ hζ
  have heq := hs.eq
  set N := maxCoordinateValuation w a with hXIdentity_2
  set M := max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) with hMdefImpl
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : maxWronskianRatio D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (scaledDifferentialMinor D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)
    have e : scaledMinorValuationRatio D w δ a k * N ^ 3 = w (scaledDifferentialMinor D δ a k) := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hnb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = N := by
    simp only [hXIdentity_2, maxCoordinateValuation, univEqMax_9]
    simp [evalEqZero_3, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have hValueNeZero_39 : w (a 0) < N := p0
  have hMvPolynomialIdentity_43 : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, b2Impl⟩ := existsMemEqSupUnivEq_5 w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact hValueNeZero_39
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hMvPolynomialIdentity_43)
  have singleIdentity : derivativeInProof_2 D w δ (equivPermLam 0 a) = N * w (equivPerm_8 D δ a) := by
    rw [show equivPermLam 0 a = a from rfl]
    unfold derivativeInProof_2
    rw [if_neg hValueNeZero_39.ne, if_pos b2Impl]
  have evalIdentity : derivativeInProof_2 D w δ (equivPermLam 0 (evalEqZero_3 ζ 2 a)) = N * w (equivPerm_8 D δ (evalEqZero_3 ζ 2 a)) := by
    rw [show equivPermLam 0 (evalEqZero_3 ζ 2 a) = evalEqZero_3 ζ 2 a from rfl]
    unfold derivativeInProof_2
    rw [hnb, show (evalEqZero_3 ζ 2 a) 0 = a 0 from rfl, show (evalEqZero_3 ζ 2 a) 2 = a 2 from rfl,
      if_neg hValueNeZero_39.ne, if_pos b2Impl]
  have hNonnegativeEqKey : coordinateWronskian D (evalEqZero_3 ζ 2 a) 1 3 = -(ζ ^ 2 * coordinateWronskian D a 1 3) := by
    simp [coordinateWronskian, evalEqZero_3, Derivation.leibniz, aevalMvPolynomial_21]
    ring
  have invPosCastPosLt : coordinateWronskian D (evalEqZero_3 ζ 2 a) 0 1 = ζ * coordinateWronskian D a 0 3 := by
    simp [coordinateWronskian, evalEqZero_3, Derivation.leibniz, aevalMvPolynomial_21]
    ring
  have hp : a 0 * coordinateWronskian D a 1 3 - a 1 * coordinateWronskian D a 0 3 + a 3 * coordinateWronskian D a 0 1 = 0 := by
    simp only [coordinateWronskian]
    ring
  obtain ⟨-, -, hE, -⟩ := powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs.ne
  set e := scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 + ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 *
    (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)) with he
  have hmb : scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 = e - ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 *
      (a 1 * coordinateWronskian D a 0 3 - a 3 * coordinateWronskian D a 0 1)) := by
    rw [he]
    ring
  have hdiff : equivPerm_8 D δ (evalEqZero_3 ζ 2 a) - ζ ^ 4 * equivPerm_8 D δ a =
      (2 * (a 0 ^ 8 * scaledDifferentialMinor D δ a 2 * coordinateWronskian D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * coordinateWronskian D a 1 3 * coordinateWronskian D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * coordinateWronskian D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3))) / a 2 ^ 14 := by
    rw [← powIdentity_772 (a 0) (a 1) (a 2) (a 3) ζ (coordinateWronskian D a 1 3) (coordinateWronskian D a 0 3) (coordinateWronskian D a 0 1)
      (scaledDifferentialMinor D δ a 2) e hζ heq hp]
    unfold equivPerm_8 eighthPowerDifference
    rw [hNonnegativeEqKey, invPosCastPosLt, hmb]
    simp only [evalEqZero_3, Matrix.cons_val]
    ring
  have hPowIdentity_711 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← hPowIdentity_711]
    exact mul_le_mul' (hai 0) (hplImpl 1 3)
  have hEImpl : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have hE1 : w e ≤ M * N ^ 3 := hEImpl.trans (mul_le_of_le_one_left' hw2Impl)
  have hZImpl : w (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ hE1 ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' hw2Impl).trans hY
  have hS : w (a 0 ^ 8 * scaledDifferentialMinor D δ a 2 * coordinateWronskian D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * coordinateWronskian D a 1 3 * coordinateWronskian D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * coordinateWronskian D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (scaledDifferentialMinor D δ a 2) * w (coordinateWronskian D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (hplImpl 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (coordinateWronskian D a 1 3) * w (coordinateWronskian D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (hplImpl 1 3)) (hplImpl 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (coordinateWronskian D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (hplImpl 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * scaledDifferentialMinor D δ a 2 * coordinateWronskian D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * coordinateWronskian D a 1 3 * coordinateWronskian D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * coordinateWronskian D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (scaledDifferentialMinor D δ a 2 - ζ ^ 4 * a 0 * coordinateWronskian D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) hEImpl) hZImpl
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (equivPerm_8 D δ (evalEqZero_3 ζ 2 a) - ζ ^ 4 * equivPerm_8 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, b2Impl, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ inlInr,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr inlInr) 13)]
    exact hR
  rw [singleIdentity, evalIdentity, maxIdentity_126 w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem oneIdentity_354 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem matrixDetFinThreeEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [equivPermLam, Fin.succAbove]
  ring

theorem matrixDetFinThreeEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : scaledDifferentialMinor D δ (equivPermLam 3 c) 2 = -scaledDifferentialMinor D δ c 1 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [equivPermLam, Fin.succAbove]
  ring

theorem powIdentity_1196 {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem powBoundInProof_1449 {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have hZModEqLinearCombination : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have hOneIdentity_12 : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY hZModEqLinearCombination
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY hOneIdentity_12)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have i1Impl : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have i2Impl : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have i3Impl : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le i1Impl i2Impl) i3Impl)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem powBoundInProof_1579 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := oneIdentity_354 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, powIdentity_1196 z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact powBoundInProof_1449 w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem maxIdentity_177 {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem maxIdentity_242 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1) :
    logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 1 (evalEqZero_3 ζ 2 a))) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (derivativeInProof_2 D w δ (equivPermLam 3 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have wz := oneIdentity_354 w hζ
  have hz0Impl : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    simp only [maxCoordinateValuation, univEqMax_9]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := ltOfLtOfLeZeroLtIffLt w (evalEqZero_3 ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have q3Impl : w (a 3) < maxCoordinateValuation w a := by
    have e : w (evalEqZero_3 ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have hRightNeZeroOfMulDistinct : w (a 0) < maxCoordinateValuation w a := q0
  obtain ⟨t1, -⟩ := existsMemEqSupUnivEq_5 w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact hRightNeZeroOfMulDistinct
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact q3Impl)
  have n1 : derivativeInProof_2 D w δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) = maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a))) := by
    have c0 : w (equivPermLam 1 (evalEqZero_3 ζ 2 a) 0) ≠ maxCoordinateValuation w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact q3Impl.ne
    have c2 : w (equivPermLam 1 (evalEqZero_3 ζ 2 a) 2) = maxCoordinateValuation w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold derivativeInProof_2
    rw [finCasesAcRflEq, hb, if_neg c0, if_pos c2]
  have toNNRealSubmodule : derivativeInProof_2 D w δ (equivPermLam 3 a) = maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 3 a)) := by
    unfold derivativeInProof_2
    rw [finCasesAcRflEq, if_neg (show w (equivPermLam 3 a 0) ≠ maxCoordinateValuation w a from q3Impl.ne),
      if_pos (show w (equivPermLam 3 a 2) = maxCoordinateValuation w a from t1)]
  have hN : maxCoordinateValuation w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) * maxCoordinateValuation w a ^ 2 := by
    intro i j
    have e : w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (scaledDifferentialMinor D δ a 1) ≤ max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) * maxCoordinateValuation w a ^ 3 := by
    have e1 : scaledMinorValuationRatio D w δ a 1 ≤ maxScaledMinorRatio D w δ a := Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ 1)
    have e2 : w (scaledDifferentialMinor D δ a 1) = scaledMinorValuationRatio D w δ a 1 * maxCoordinateValuation w a ^ 3 := by
      unfold scaledMinorValuationRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (powBoundInProof_1273 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs.ne).2.2.2
  have hY' : w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 + ζ * (scaledDifferentialMinor D δ a 1 + ζ ^ 4 * (a 3 * coordinateWronskian D a 0 2))) ≤
      w 2 * (max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) * maxCoordinateValuation w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have frameInProof_9 : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, aevalMvPolynomial_21, smul_zero, add_zero, smul_eq_mul]
  have e1 : equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) = ((ζ * a 3) ^ 7 * (-scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold equivPerm_8 eighthPowerDifference coordinateWronskian
    rw [matrixDetFinThreeEq_5]
    rfl
  have e3Impl : equivPerm_8 D δ (equivPermLam 3 a) = (a 3 ^ 7 * (-scaledDifferentialMinor D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold equivPerm_8 eighthPowerDifference coordinateWronskian
    rw [matrixDetFinThreeEq_2]
    rfl
  have ha1Impl := hs.ne 1
  have hB := powBoundInProof_1579 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3) (scaledDifferentialMinor D δ a 1)
    ((equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a)) (maxCoordinateValuation w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (hplImpl 0 2) (hplImpl 2 3) hmi hY' (by
      rw [e1, e3Impl, frameInProof_9]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) ≤
      w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 := by
    have hpos : 0 < maxCoordinateValuation w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc maxCoordinateValuation w a * w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) * maxCoordinateValuation w a ^ 13
        = w (equivPerm_8 D δ (equivPermLam 1 (evalEqZero_3 ζ 2 a)) + ζ ^ 3 * equivPerm_8 D δ (equivPermLam 3 a)) * maxCoordinateValuation w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 * maxCoordinateValuation w a ^ 13) := hB
      _ = w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 * maxCoordinateValuation w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, toNNRealSubmodule, maxIdentity_177 w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem maxIdentity_198 {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : logLeNatAbs c ≤ logLeNatAbs c')
    (h : logLeNatAbs (max u c) = logLeNatAbs (max v c)) : logLeNatAbs (max u c') = logLeNatAbs (max v c') := by
  have key : ∀ x : Γ, logLeNatAbs (max x c') = max (logLeNatAbs (max x c)) (logLeNatAbs c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [maxIdentity_21 hx hc', maxIdentity_21 hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem maxIdentity_70 {x0 x1 x2Impl powBoundInProof_2 y0Impl y1Impl y2 hRLeY c : Γ} (hc : c ≠ 0)
    (h0 : logLeNatAbs (max x0 c) = logLeNatAbs (max y0Impl c)) (h1 : logLeNatAbs (max x1 c) = logLeNatAbs (max y1Impl c))
    (h2 : logLeNatAbs (max x2Impl c) = logLeNatAbs (max y2 c)) (h3 : logLeNatAbs (max powBoundInProof_2 c) = logLeNatAbs (max hRLeY c)) :
    logLeNatAbs (max (max x0 (max x1 (max x2Impl powBoundInProof_2))) c) = logLeNatAbs (max (max y0Impl (max y1Impl (max y2 hRLeY))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (maxIff.mp e).2
  have f : ∀ x y : Γ, logLeNatAbs (max (max x y) c) = max (logLeNatAbs (max x c)) (logLeNatAbs (max y c)) := fun x y => by
    rw [← maxIdentity_21 (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem maxIdentity_228 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (aevalMvPolynomial_21 : D ζ = 0) (detFinThree_18 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (hq : firstPairValuationRatio w (evalEqZero_3 ζ 2 a) < 1)
    (hE : w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2 ≠ 0) :
    logLeNatAbs (max (univSup_4 D w δ (evalEqZero_3 ζ 2 a)) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) =
      logLeNatAbs (max (univSup_4 D w δ a) (w 2 * max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 2)) := by
  have e0 := maxIdentity_240 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  have e1 := maxIdentity_242 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  have e2 := maxIdentity_190 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  have e3Impl := maxIdentity_282 D w δ h2 hA ζ hζ aevalMvPolynomial_21 detFinThree_18 a hs hq
  unfold univSup_4
  rw [univEqMax_9, univEqMax_9]
  have r : max (derivativeInProof_2 D w δ (equivPermLam 0 a)) (max (derivativeInProof_2 D w δ (equivPermLam 1 a))
      (max (derivativeInProof_2 D w δ (equivPermLam 2 a)) (derivativeInProof_2 D w δ (equivPermLam 3 a)))) =
      max (derivativeInProof_2 D w δ (equivPermLam 0 a)) (max (derivativeInProof_2 D w δ (equivPermLam 3 a))
      (max (derivativeInProof_2 D w δ (equivPermLam 2 a)) (derivativeInProof_2 D w δ (equivPermLam 1 a)))) := by ac_rfl
  rw [r]
  exact maxIdentity_70 hE e0 e1 e2 e3Impl

theorem maxIdentity_182 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1) :
    logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, false))) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (univSup_4 D (S.w d) (S.δ d) a) (S.finsuppStrictBound 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [twoNeZeroSizeEq S d]; exact S.small
  have hA := S.ap d
  have detFinThree_18 := powBoundInProof_1441 hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨hE0, hfl⟩ := maxDistinct_4 S a z X hz hs hB d h0 m0
  have hClosedBallMembership : X ≠ 0 := hB.1
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [twoNeZeroSizeEq S d]; exact mul_ne_zero hw2Impl (pow_ne_zero 2 hE0)
  have hc' : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero hw2Impl hClosedBallMembership
  have hl : logLeNatAbs (S.w d 2 * max (maxWronskianRatio D (S.w d) a) (maxScaledMinorRatio D (S.w d) (S.δ d) a) ^ 2) ≤
      logLeNatAbs (S.finsuppStrictBound 2 * X) := by
    rw [twoNeZeroSizeEq S d, mulBoundInProof_5 hw2Impl (pow_ne_zero 2 hE0), mulBoundInProof_5 hw2Impl hClosedBallMembership, pow_two, mulBoundInProof_5 hE0 hE0]
    linarith
  have hch : subMemSubmodule a (algebraMap K F z) (2, false) = evalEqZero_3 (algebraMap K F z) 2 a := by
    simp [subMemSubmodule, resultantIffRoots]
  rw [hch]
  cases s
  · have hq' : firstPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact maxIdentity_198 hc hc' hl
      (maxIdentity_228 D (S.w d) (S.δ d) h2 hA _ hζ aevalMvPolynomial_21 detFinThree_18 a hs           hq' hc)
  · have hsa : SubMatrixRelEqCases D (existsFrameFlat a) := by
      have e : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : evalEqZero_3 (algebraMap K F z) 2 (existsFrameFlat a) = existsFrameFlat (evalEqZero_3 (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : subMemSubmodule a (algebraMap K F z) (2, true) = existsFrameFlat (evalEqZero_3 (algebraMap K F z) 2 a) := by
      simp [subMemSubmodule, resultantIffRoots]
    have hq' : firstPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) 2 (existsFrameFlat a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, hnuImpl⟩ := univSupIdentity_12 D (S.w d) (S.δ d) a
    have hc2Impl : S.w d 2 * max (maxWronskianRatio D (S.w d) (existsFrameFlat a)) (maxScaledMinorRatio D (S.w d) (S.δ d) (existsFrameFlat a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := maxIdentity_228 D (S.w d) (S.δ d) h2 hA _ hζ aevalMvPolynomial_21 detFinThree_18 (existsFrameFlat a) hsa hq' hc2Impl
    rw [hf, (univSupIdentity_12 D (S.w d) (S.δ d) (evalEqZero_3 (algebraMap K F z) 2 a)).2.2, hep, hjm, hnuImpl] at key
    exact maxIdentity_198 hc hc' hl key

theorem maxIdentity_257 (hR : ValuationSubmonoidCondition) (hC : Choice) (hT : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (hB : NumberFieldFinrankCondition_5 S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (minpolyIdentity : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) =
      logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) (S.finsuppStrictBound 2 * X)) := by
  have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have mvPolynomialInProof_20 : padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
      univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) minpolyIdentity.choose) := by
    unfold padicIntIffValuation
    rw [dif_neg hd, dif_pos minpolyIdentity]
  have hB0 := maxIdentity_188 hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [aIdentity_140] at hB0
  rw [e0, mvPolynomialInProof_20, ← hB0]
  have hq := minpolyIdentity.choose_spec
  generalize minpolyIdentity.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [univSupIdentity_11 D (S.w d) (S.δ d) a _ i s]
  have matrixEqInr_5 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases matrixEqInr_5 with rfl | rfl | rfl
  · rw [aIdentity_140]
  · rw [univSupIdentity_6 D (S.w d) (S.δ d) a _ hs s hq]
  · exact maxIdentity_182 hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end submoduleInProof_397

theorem submoduleInProof_397 : submoduleInProof_22 ForAllDataMaxCondition := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2InProof_3 : S.w d 2 < 1 := by rw [submoduleInProof_397.twoNeZeroSizeEq S d]; exact S.small
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) S.small S.subgroupEquivIdentity hζ hs
  have carrierInProof_16 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2InProof_3 (S.ap d) hζ hs
  have argumentInProof := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases intermediateFieldFrame : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, hq0Impl⟩ := intermediateFieldFrame
    obtain ⟨s1, hs1⟩ := argumentInProof i0 ⟨t0, hq0Impl⟩
    have e0 := ((hC0Impl (i0, t0)).2 hq0Impl).2.1
    have mvPolynomialInProof_20 := ((carrierInProof_16 (i0, s1)).2 hs1).2.1
    by_cases D0Impl : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) ∧
        submoduleInProof_397.DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
    · by_cases Dd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
          submoduleInProof_397.DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
      · obtain ⟨⟨i1Impl, t1⟩, r1, d1⟩ := D0Impl
        obtain ⟨⟨i2Impl, t2⟩, r2, d2⟩ := Dd
        have f1 : i1Impl = i0 := ((hC0Impl (i0, t0)).2 hq0Impl).2.2 (i1Impl, t1) r1
        have f2 : i2Impl = i0 := ((carrierInProof_16 (i0, s1)).2 hs1).2.2 (i2Impl, t2) r2
        rw [((hC0Impl (i1Impl, t1)).2 r1).2.1, ((carrierInProof_16 (i2Impl, t2)).2 r2).2.1, submoduleInProof_397.nonnegativeIdentity_6,
          submoduleInProof_397.nonnegativeIdentity_6, if_pos d1, if_pos d2, f1, f2]
        exact submoduleInProof_397.maxIdentity_194 (submoduleInProof_397.nonnegativeInProof_3 S a _ d i0 t2 t1)
      · exact submoduleInProof_397.maxIdentity_227 hR hC hT S a z X hz hs hB d ⟨(i0, t0), hq0Impl⟩
          (fun h => Dd (h.mp D0Impl))
    · by_cases Dd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ∧
          submoduleInProof_397.DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
      · exact submoduleInProof_397.maxIdentity_227 hR hC hT S a z X hz hs hB d ⟨(i0, t0), hq0Impl⟩
          (fun h => D0Impl (h.mpr Dd))
      · have n0 : ¬ submoduleInProof_397.DisjointSubgroupEquivCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i0, t0)) :=
          fun h => D0Impl ⟨_, hq0Impl, h⟩
        have nd : ¬ submoduleInProof_397.DisjointSubgroupEquivCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i0, s1)) :=
          fun h => Dd ⟨_, hs1, h⟩
        rw [e0, mvPolynomialInProof_20, submoduleInProof_397.nonnegativeIdentity_6, submoduleInProof_397.nonnegativeIdentity_6, if_neg n0, if_neg nd,
          submoduleInProof_397.univSupIdentity_11 D (S.w d) (S.δ d) a _ i0 s1,
          submoduleInProof_397.univSupIdentity_11 D S.finsuppStrictBound S.δ0 a _ i0 t0]
        exact submoduleInProof_397.maxIdentity_188 hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, hq0Impl⟩) (fun q r h => D0Impl ⟨q, r, h⟩)
  · by_cases mvPowerSeries : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
    · exact submoduleInProof_397.maxIdentity_141 hR hC hT S a z X hz hs hB d intermediateFieldFrame mvPowerSeries
    · have e0 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
          if h : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 then
            univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) h.choose) else univSup_4 D S.finsuppStrictBound S.δ0 a := by
        unfold padicIntIffValuation; rw [dif_neg intermediateFieldFrame]
      have mvPolynomialInProof_20 : padicIntIffValuation D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 then
            univSup_4 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) h.choose) else univSup_4 D (S.w d) (S.δ d) a := by
        unfold padicIntIffValuation; rw [dif_neg mvPowerSeries]
      by_cases M0 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
      · have AlgebraicNumbersMatrixIntermediate : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, submoduleInProof_397.oneStrictBound_86 S d _ M0.choose_spec⟩
        have submoduleEqM : AlgebraicNumbersMatrixIntermediate.choose = M0.choose :=
          submoduleInProof_397.qIdentity_28 (S.w d) a _ hζ hs _ _ AlgebraicNumbersMatrixIntermediate.choose_spec
            (submoduleInProof_397.oneStrictBound_86 S d _ M0.choose_spec)
        rw [e0, mvPolynomialInProof_20, dif_pos M0, dif_pos AlgebraicNumbersMatrixIntermediate, submoduleEqM]
        exact submoduleInProof_397.maxIdentity_188 hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨intermediateFieldFrame, Or.inl M0.choose_spec⟩) (fun q r _ => intermediateFieldFrame ⟨q, r⟩)
      · by_cases AlgebraicNumbersMatrixIntermediate : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
        · exact submoduleInProof_397.maxIdentity_257 hR hC hT S a z X hz hs hB d intermediateFieldFrame mvPowerSeries
            (fun q h => M0 ⟨q, h⟩) AlgebraicNumbersMatrixIntermediate
        · rw [e0, mvPolynomialInProof_20, dif_neg M0, dif_neg AlgebraicNumbersMatrixIntermediate]
          have := submoduleInProof_397.maxIdentity_188 hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨intermediateFieldFrame, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => intermediateFieldFrame ⟨q, r⟩)
          rwa [submoduleInProof_397.aIdentity_140] at this

end Arithmetic.FourTermEighthPowers
