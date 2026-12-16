import P.DiophantineApplications.WronskianRatioBounds.FieldIdentity

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.StdElimCondition
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16

def idealIdentity (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)
theorem idealIdentityIdentity_2 (x y : ℝ) (k j : ℤ) : idealIdentity x k * idealIdentity y j = idealIdentity (x + y) (k + j) := by
  unfold idealIdentity; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl
theorem idealIdentityIdentity (x : ℝ) (k : ℤ) : (idealIdentity x k)⁻¹ = idealIdentity (-x) (-k) := by
  unfold idealIdentity; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl
theorem idealIdentityEqX (x : ℝ) (k : ℤ) : logLeNatAbs (idealIdentity x k) = x := by simp [logLeNatAbs, idealIdentity]
theorem primrecSuccIdentity_114 (x : ℝ) (k : ℤ) : primrecSucc (idealIdentity x k) = -k := by simp [primrecSucc, idealIdentity]
theorem idealIdentityIdentity_11 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = idealIdentity x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [idealIdentity]⟩
theorem idealIdentityIdentity_14 : (1 : Γ) = idealIdentity 0 0 := rfl
theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by rw [idealIdentityIdentity_14, idealIdentityEqX]
theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by rw [idealIdentityIdentity_14, primrecSuccIdentity_114]; rfl
theorem mulBoundInProof_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; obtain ⟨y, j, rfl⟩ := idealIdentityIdentity_11 b hb
  rw [idealIdentityIdentity_2, idealIdentityEqX, idealIdentityEqX, idealIdentityEqX]
theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; obtain ⟨y, j, rfl⟩ := idealIdentityIdentity_11 b hb
  rw [idealIdentityIdentity_2, primrecSuccIdentity_114, primrecSuccIdentity_114, primrecSuccIdentity_114]; ring
theorem logInvEq {a : Γ} (ha : a ≠ 0) : logLeNatAbs a⁻¹ = -logLeNatAbs a := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; rw [idealIdentityIdentity, idealIdentityEqX, idealIdentityEqX]
theorem primrecSuccIdentity_4 {a : Γ} (ha : a ≠ 0) : primrecSucc a⁻¹ = -primrecSucc a := by
  obtain ⟨x, k, rfl⟩ := idealIdentityIdentity_11 a ha; rw [idealIdentityIdentity, primrecSuccIdentity_114, primrecSuccIdentity_114]
theorem subEqCard_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [valueEqZero_15]
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem primrecSuccIdentity_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ ha) ha, ih]; push_cast; ring
theorem mvPolynomialEqAeval_8 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : logLeNatAbs a = logLeNatAbs b) (h2 : primrecSucc a = primrecSucc b) : a = b :=
  le_antisymm ((multiplicativeIff ha hb).2 (Or.inr ⟨h1, h2.ge⟩)) ((multiplicativeIff hb ha).2 (Or.inr ⟨h1.symm, h2.le⟩))
theorem valueNonpos_10 {a : Γ} (ha : a ≠ 0) (h : a ≤ 1) : logLeNatAbs a ≤ 0 := by
  rcases (multiplicativeIff ha one_ne_zero).1 h with h | ⟨h, -⟩
  · rw [valueEqZero_15] at h; exact h.le
  · rw [valueEqZero_15] at h; exact h.le
theorem zLtOne {a : Γ} (ha : a ≠ 0) (h : logLeNatAbs a < 0) : a < 1 :=
  lt_of_le_of_ne ((multiplicativeIff ha one_ne_zero).2 (Or.inl (by rwa [valueEqZero_15])))
    fun e => by rw [e, valueEqZero_15] at h; exact lt_irrefl _ h
theorem oneLtA {a : Γ} (ha : a ≠ 0) (h : 0 < logLeNatAbs a) : 1 < a :=
  lt_of_le_of_ne ((multiplicativeIff one_ne_zero ha).2 (Or.inl (by rwa [valueEqZero_15])))
    fun e => by rw [← e, valueEqZero_15] at h; exact lt_irrefl _ h
theorem aLeOne {a : Γ} (ha : a ≠ 0) (h1 : logLeNatAbs a ≤ 0) (h2 : 0 ≤ primrecSucc a) : a ≤ 1 := by
  refine (multiplicativeIff ha one_ne_zero).2 ?_
  rcases h1.lt_or_eq with h | h
  · exact Or.inl (by rwa [valueEqZero_15])
  · exact Or.inr ⟨by rw [h, valueEqZero_15], by rw [normRightCongrRight]; exact h2⟩
theorem primrecSuccNonneg_6 {a : Γ} (ha : a ≠ 0) (h0 : logLeNatAbs a = 0) (h : a ≤ 1) : 0 ≤ primrecSucc a := by
  rcases (multiplicativeIff ha one_ne_zero).1 h with h | ⟨-, h⟩
  · rw [valueEqZero_15, h0] at h; exact absurd h (lt_irrefl _)
  · rwa [normRightCongrRight] at h
theorem oneLeA {a : Γ} (ha : a ≠ 0) (h0 : logLeNatAbs a = 0) (h : primrecSucc a ≤ 0) : 1 ≤ a :=
  (multiplicativeIff one_ne_zero ha).2 (Or.inr ⟨by rw [valueEqZero_15, h0], by rwa [normRightCongrRight]⟩)

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem oneIdentity_83 {t : F} {w : Valuation F Γ} (hw : w ∈ valuationInProof K t) : w t = 1 := by
  simpa using hw.2 Polynomial.X

def existsMatrixTrace (S : DualNumberInProof 2 K F D) (g t : F) (k : ℕ) : ℝ := logLeNatAbs (S.finsuppStrictBound g) - k * max 0 (logLeNatAbs (S.finsuppStrictBound t))
def lamToNNReal (S : DualNumberInProof 2 K F D) (g t : F) (k : ℕ) (d : S.Dir) : ℤ :=
  primrecSucc (S.w d g) - k * (if 0 < logLeNatAbs (S.finsuppStrictBound t) then primrecSucc (S.w d t) else 0)

theorem flat (S : DualNumberInProof 2 K F D) {t : F} (ht : t ≠ 0) (hns : ¬ (S.finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ S.finsuppStrictBound (t - ι c) < 1))
    (h0 : logLeNatAbs (S.finsuppStrictBound t) = 0) (d : S.Dir) : S.w d t = 1 := by
  have e1 : S.finsuppStrictBound t = 1 := mvPolynomialEqAeval_8 ((Valuation.ne_zero_iff _).2 ht) one_ne_zero (by rw [h0, valueEqZero_15])
    (by rw [S.hPrimrecSuccEqZero, normRightCongrRight])
  push_neg at hns
  obtain ⟨c, hc⟩ := hns e1
  have hc1 : S.finsuppStrictBound (ι c) = 1 := by
    have := S.finsuppStrictBound.map_sub_eq_of_lt_left (x := t) (y := t - ι c) (by rw [e1]; exact hc)
    rwa [sub_sub_cancel, e1] at this
  have c0 : ι c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  have hd1Impl : S.w d (ι c) = 1 := mvPolynomialEqAeval_8 ((Valuation.ne_zero_iff _).2 c0) one_ne_zero
    (by rw [S.size, hc1, valueEqZero_15]) (by rw [S.const, normRightCongrRight])
  have := (S.w d).map_add_eq_of_lt_right (x := t - ι c) (y := ι c) (by rw [hd1Impl]; exact oneStrictBound_2 (S := S) d hc)
  rwa [sub_add_cancel, hd1Impl] at this

variable {base : Set F} {algebraMapIff : (F → F) → Set F}

theorem lenIdentity (C : Complex 2 K F D base algebraMapIff) {z z' : C.V} {d : (C.S z).Dir} {d' : (C.S z').Dir}
    (he : C.Edge ⟨z, d⟩ ⟨z', d'⟩) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (ht0Impl : t ≠ 0)
    (hT : g ∈ algebraMapIff ((C.S z).δ d) ∧ t ∈ algebraMapIff ((C.S z).δ d) ∧ t⁻¹ ∈ algebraMapIff ((C.S z).δ d))
    (hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0) :
    ∃ len : ℝ, 0 < len ∧ existsMatrixTrace (C.S z') g t k = existsMatrixTrace (C.S z) g t k - len * lamToNNReal (C.S z) g t k d := by
  obtain ⟨-, len, hlen, hl⟩ := C.edge _ _ he
  have eg := (hl g hT.1).2.1
  have etaleLam := (hl t hT.2.1).2.1
  have condInr := (hl t⁻¹ hT.2.2).2.2
  simp only [] at eg etaleLam condInr
  rw [(C.S z').size, (C.S z).size] at eg etaleLam
  have t0 : ∀ (S : DualNumberInProof 2 K F D) (d : S.Dir), S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 ht0Impl
  refine ⟨len, hlen, ?_⟩
  unfold existsMatrixTrace lamToNNReal
  rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with h | h | h
  · have h1 : (C.S z).w d t ≤ 1 := (zLtOne (t0 _ _) (by rw [(C.S z).size]; exact h)).le
    have h2 := valueNonpos_10 (t0 _ _) ((hl t hT.2.1).2.2.1 h1)
    rw [(C.S z').size] at h2
    rw [max_eq_left h.le, max_eq_left h2, if_neg (not_lt.2 h.le), eg]; push_cast; ring
  · have h2 : logLeNatAbs ((C.S z').finsuppStrictBound t) = 0 := by rw [etaleLam, h, hflatImpl h d]; simp
    rw [h, h2, if_neg (lt_irrefl _), eg]; push_cast;  ring
  · have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (oneLtA (t0 _ _) (by rw [(C.S z).size]; exact h))).le
    have h2 := valueNonpos_10 ((Valuation.ne_zero_iff _).2 (inv_ne_zero ht0Impl)) (condInr.1 h1)
    rw [map_inv₀, logInvEq (t0 _ _), (C.S z').size] at h2
    rw [max_eq_right h.le, max_eq_right (by linarith), if_pos h, eg, etaleLam]; push_cast; ring

theorem relativeInequalityAt_15 (C : Complex 2 K F D base algebraMapIff) {z : C.V} {g t : F} (k : ℕ) (hg0 : g ≠ 0) (ht0Impl : t ≠ 0)
    (hmax : ∀ z', existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k)
    (hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0)
    (hz : ¬ ValuationCondition_21 C t z) (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ)
    (hgl : g ∈ placeMax K t k) : ∀ d, lamToNNReal (C.S z) g t k d = 0 := by
  have genIdentity : ∀ d, (C.S z).w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hg0
  have matrixInProof_26 : ∀ d, (C.S z).w d t ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 ht0Impl
  have nonneg : ∀ d, 0 ≤ lamToNNReal (C.S z) g t k d := by
    intro d
    rcases C.kinds z d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨len, hlen, e⟩ := lenIdentity C he k hg0 ht0Impl (hT _) (hflatImpl z hz)
      have := hmax z'
      rw [e] at this
      have : (0 : ℝ) ≤ lamToNNReal (C.S z) g t k d := by
        by_contra h; push_neg at h; nlinarith
      exact_mod_cast this
    · have rationalPointAlgebraicNumbersMem := (hR' g (hR g hb.1).1).2.2
      have addBoundMinpolyIdentity := (hR' t (hR t hb.2).1).2.2
      have sumMemMulCommMem := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, primrecSuccIdentity_4 (matrixInProof_26 d)] at sumMemMulCommMem
      have : primrecSucc ((C.S z).w d t) = 0 := by omega
      unfold lamToNNReal; rw [this]; simp only [mul_zero, ite_self, sub_zero]; exact rationalPointAlgebraicNumbersMem
    · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
      have inlInrSubmodule := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨etaleLam, ht1Impl⟩ := hu t (hT _).2.1
      obtain ⟨-, hi1⟩ := hu t⁻¹ (hT _).2.2
      have un : ∀ x : F, x ≠ 0 → u x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
      unfold lamToNNReal; rw [eg]
      rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        have := ht1Impl (zLtOne (matrixInProof_26 d) (by rw [(C.S z).size]; exact h)).le
        rw [max_eq_left this, one_pow] at inlInrSubmodule
        simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
      · rw [if_neg (by rw [h]; exact lt_irrefl _)]
        have := ht1Impl (aLeOne (matrixInProof_26 d) (by rw [(C.S z).size, h]) (by rw [hflatImpl z hz h d]))
        rw [max_eq_left this, one_pow] at inlInrSubmodule
        simpa using primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
      · rw [if_pos h, etaleLam]
        have h1 : (C.S z).w d t⁻¹ ≤ 1 := by
          rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ (oneLtA (matrixInProof_26 d) (by rw [(C.S z).size]; exact h))).le
        have := primrecSuccNonneg_6 (un _ (inv_ne_zero ht0Impl)) (hu1 _) (hi1 h1)
        rw [map_inv₀, primrecSuccIdentity_4 (un t ht0Impl)] at this
        have hDir_2 : 1 ≤ u t := oneLeA (un t ht0Impl) (hu1 t) (by omega)
        rw [max_eq_right hDir_2] at inlInrSubmodule
        rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
        · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rw [primrecSuccIdentity_2 (un t ht0Impl)] at h'; omega
  have fg := (C.S z).fin g
  have finiteTypeEqSpec := (C.S z).fin t
  have fin : (Function.support fun d => lamToNNReal (C.S z) g t k d).Finite := by
    refine (fg.union finiteTypeEqSpec).subset fun d hd => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hd (by simp [lamToNNReal, h.1, h.2])
  have sum : ∑ᶠ d, lamToNNReal (C.S z) g t k d = 0 := by
    unfold lamToNNReal
    by_cases h : 0 < logLeNatAbs ((C.S z).finsuppStrictBound t)
    · simp only [if_pos h]
      rw [finsum_sub_distrib fg (finiteTypeEqSpec.subset fun d hd => by
        simp only [Function.mem_support, ne_eq] at hd ⊢; exact fun e => hd (by rw [e, mul_zero])),
        ← mul_finsum (fun d => primrecSucc ((C.S z).w d t)) (k : ℤ), (C.S z).sum g, (C.S z).sum t]; simp
    · simp only [if_neg h, mul_zero, sub_zero]; exact (C.S z).sum g
  intro d
  refine le_antisymm ?_ (nonneg d)
  rw [← sum]; exact single_le_finsum d fin nonneg

theorem isLocallyConstantInProof [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base algebraMapIff) (core : Core C)
    (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {g t : F} (k : ℕ) (hg0 : g ≠ 0) (hD : D t ≠ 0) (h1 : (1 : F) ∈ base)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ) (hgl : g ∈ placeMax K t k)
    (hle : ∀ x, ValuationCondition_21 C t x → logLeNatAbs ((C.S x).finsuppStrictBound g) ≤ 0) : ∀ z, existsMatrixTrace (C.S z) g t k ≤ 0 := by
  have ht0Impl : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0 :=
    fun z hz h0 d => by
      rw [flat (C.S z) ht0Impl (fun ⟨a, b⟩ => hz (valuationInProof_8 _ (hN z) a b)) h0 d, normRightCongrRight]
  have hV : ∀ x, ValuationCondition_21 C t x → existsMatrixTrace (C.S x) g t k ≤ 0 := fun x hx => by
    unfold existsMatrixTrace; rw [oneIdentity_83 hx, valueEqZero_15, max_self, mul_zero, sub_zero]; exact hle x hx
  haveI := C.finite
  haveI : Nonempty C.V := ⟨C.root⟩
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => existsMatrixTrace (C.S z) g t k
  suffices existsMatrixTrace (C.S z) g t k ≤ 0 from fun y => (hz y).trans this
  by_contra hpos
  push_neg at hpos
  obtain ⟨x, hx⟩ := existsValuationCondition_2 C core hN h1 hb.2 (fun δ => (hT δ).2.1) hD
  have key : ∀ y, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) z y →
      existsMatrixTrace (C.S y) g t k = existsMatrixTrace (C.S z) g t k := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail y y' _ hyyImpl ih =>
      obtain ⟨d, d', he⟩ := hyyImpl
      have ny : ¬ ValuationCondition_21 C t y := fun h => by have := hV y h; linarith
      have hmax : ∀ z', existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S y) g t k := fun z' => ih ▸ hz z'
      obtain ⟨len, -, e⟩ := lenIdentity C he k hg0 ht0Impl (hT _) (hflatImpl y ny)
      rw [e, relativeInequalityAt_15 C k hg0 ht0Impl hmax hflatImpl ny hb hT hgl d, ih]; simp
  have := key x (relationGtEdge C _ _)
  have := hV x hx
  linarith

end Arithmetic.TwoAdicEighthPowers.StdElimCondition
