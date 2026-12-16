import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.RelativeInequalityAt

set_option linter.unusedSectionVars false

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def subringInProof_19 (x : AlgebraicNumbers × List ℤ) : subringInProof_16 :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + OptionToListOptionSomeIffTheory.ev (x.2.map fun n : ℤ => (n : AlgebraicNumbers)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem surjectiveSubring : Function.Surjective subringInProof_19 := by
  rintro ⟨z, g, hg, hz⟩
  have e : OptionToListOptionSomeIffTheory.mNePolynomial ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, OptionToListOptionSomeIffTheory.coeffEqGetD, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, OptionToListOptionSomeIffTheory.mvPolynomialEqRange_2, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem computableGtAlgebraMap_3 : Computable fun x => algebraMap subringInProof_16 AlgebraicNumbers (subringInProof_19 x) := by
  have t : ComputablePred fun x : AlgebraicNumbers × List ℤ =>
      x.1 ^ x.2.length + OptionToListOptionSomeIffTheory.ev (x.2.map fun n : ℤ => (n : AlgebraicNumbers)) x.1 = 0 := by
    unfold OptionToListOptionSomeIffTheory.ev
    exact affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (affineHeightIdeal.computableGt_2 t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold subringInProof_19
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + OptionToListOptionSomeIffTheory.mNePolynomial x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [OptionToListOptionSomeIffTheory.coeffEqGetD, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, OptionToListOptionSomeIffTheory.mvPolynomialEqRange_2, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : AlgebraicNumbersSurjSurjectiveClass subringInProof_16 where
  supportEqUpdate n := subringInProof_19 ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := surjectiveSubring x; ⟨Encodable.encode y, by simpa using h⟩
  comp := computableGtAlgebraMap_3.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem subringInProof_7.existsArithmeticAbelianHeights {n : A → ℕ} (h : Computable n) : subringInProof_7 e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), affineHeightIdeal.computableGtPair (Computable.const 0) (affineHeightIdeal.mul (Computable.const 2) h),
    fun _ _ _ => by simp [VarNatNegPairCases.eval, powLeDist_2]⟩

theorem subringInProof_7.of_eqImpl (h : subringInProof_7 e F) (k : ∀ a i v, F a i v = G a i v) : subringInProof_7 e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem subringInProof_7.comp (h : subringInProof_7 e F) {g : B → A} (hg : Computable g) : subringInProof_7 e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem subringInProof_7.coeffEqSupport {c : A → R} (h : Computable fun a => algebraMap R AlgebraicNumbers (c a)) :
    subringInProof_7 e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := OptionToListOptionSomeIffTheory.existsPartrecDom
    (r := fun x : A × ℕ => algebraMap R AlgebraicNumbers (supportEqUpdate x.2) = algebraMap R AlgebraicNumbers (c x.1))
    (affineHeightIdeal.computablePredIdentity (AlgebraicNumbersSurjSurjectiveClass.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (AlgebraicNumbersSurjSurjectiveClass.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), affineHeightIdeal.computableGtPair (Computable.const 0)
    (affineHeightIdeal.add (affineHeightIdeal.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [VarNatNegPairCases.eval, powLeDist_2, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, AlgebraicNumbersSurjSurjectiveClass.inj (k₂ a)]

theorem subringInProof_7.contDiffAtEqFderiv_2 {n : A → ℕ} (h : Computable n) : subringInProof_7 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), affineHeightIdeal.computableGtPair (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem subringInProof_7.aevalIff : subringInProof_7 e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (subringInProof_7.contDiffAtEqFderiv_2 (Computable.const 0)).of_eqImpl fun _ _ _ => Nat.cast_zero

theorem subringInProof_7.ackMembership : subringInProof_7 e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (subringInProof_7.contDiffAtEqFderiv_2 (Computable.const 1)).of_eqImpl fun _ _ _ => Nat.cast_one

theorem subringInProof_7.ofNatGt (n : ℕ) [n.AtLeastTwo] :
    subringInProof_7 e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (subringInProof_7.contDiffAtEqFderiv_2 (Computable.const n)).of_eqImpl fun _ _ _ => Nat.cast_ofNat

theorem subringInProof_7.add (h : subringInProof_7 e F) (k : subringInProof_7 e G) : subringInProof_7 e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 2) (affineHeightIdeal.computableGtPair ht hs),
    fun a i v => by simp only [h, k, VarNatNegPairCases.eval]⟩

theorem subringInProof_7.mul (h : subringInProof_7 e F) (k : subringInProof_7 e G) : subringInProof_7 e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 3) (affineHeightIdeal.computableGtPair ht hs),
    fun a i v => by simp only [h, k, VarNatNegPairCases.eval]⟩

theorem subringInProof_7.existsCharZeroIsAlgClosed (h : subringInProof_7 e F) : subringInProof_7 e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), affineHeightIdeal.computableGtPair (Computable.const 4) ht,
    fun a i v => by simp only [h, VarNatNegPairCases.eval]⟩

theorem subringInProof_7.fderivIdentity (h : subringInProof_7 e F) : subringInProof_7 e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), affineHeightIdeal.computableGtPair (Computable.const 5) ht,
    fun a i v => by simp only [h, VarNatNegPairCases.eval]⟩

theorem subringInProof_7.intermediateFieldGt (h : subringInProof_7 e F) (k : subringInProof_7 e G) : subringInProof_7 e fun a i v => F a i v - G a i v :=
  (h.add k.existsCharZeroIsAlgClosed).of_eqImpl fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem subringInProof_7.evalLePow (h : subringInProof_7 e F) (k : subringInProof_7 e G) : subringInProof_7 e fun a i v => F a i v / G a i v :=
  (h.mul k.fderivIdentity).of_eqImpl fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem subringInProof_7.int {n : A → ℤ} (h : Computable n) : subringInProof_7 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((subringInProof_7.contDiffAtEqFderiv_2 (affineHeightIdeal.computableGtToNat h)).intermediateFieldGt (subringInProof_7.contDiffAtEqFderiv_2 (affineHeightIdeal.computableGtToNat (affineHeightIdeal.computableGt_15 h)))).of_eqImpl fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem subringInProof_7.computableGt_2 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : subringInProof_7 e F) (k : subringInProof_7 e G) :
    subringInProof_7 e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (affineHeightIdeal.computableGt_2 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem subringInProof_7.instRangeSum {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : subringInProof_7 e F) {l : A → List B}
    (hl : Computable l) : subringInProof_7 e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (VarNatNegPairCases.nat 0).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 2) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [VarNatNegPairCases.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem subringInProof_7.prodGt_6 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : subringInProof_7 e F) {l : A → List B}
    (hl : Computable l) : subringInProof_7 e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (VarNatNegPairCases.nat 1).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 3) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [VarNatNegPairCases.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem subringInProof_7.pow (h : subringInProof_7 e F) {n : A → ℕ} (hn : Computable n) : subringInProof_7 e fun a i v => F a i v ^ n a :=
  (subringInProof_7.prodGt_6 (h.comp (Computable.fst (β := ℕ))) (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ => by simp

theorem subringInProof_7.submonoidGtRange {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : subringInProof_7 e F) {n : A → ℕ}
    (hn : Computable n) : subringInProof_7 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (subringInProof_7.instRangeSum h (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ => rfl

theorem subringInProof_7.matrixGtRange {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : subringInProof_7 e F) {n : A → ℕ}
    (hn : Computable n) : subringInProof_7 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (subringInProof_7.prodGt_6 h (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ => rfl

theorem subringInProof_7.submonoidGtSum [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, subringInProof_7 e (F k)) :
    subringInProof_7 e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, subringInProof_7 e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact subringInProof_7.aevalIff
  | cons k s hk ih => exact ((h k).add ih).of_eqImpl fun _ _ _ => by rw [Finset.sum_cons]

theorem subringInProof_7.matrixGtProd [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, subringInProof_7 e (F k)) :
    subringInProof_7 e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, subringInProof_7 e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact subringInProof_7.ackMembership
  | cons k s hk ih => exact ((h k).mul ih).of_eqImpl fun _ _ _ => by rw [Finset.prod_cons]

theorem subringInProof_7.eq (h : subringInProof_7 e F) (k : subringInProof_7 e G) : frameInProof e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 0) (affineHeightIdeal.computableGtPair ht hs),
    fun a i v => by simp only [h, k, BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem frameInProof.congr (h : frameInProof e P) (k : ∀ a i v, P a i v ↔ Q a i v) : frameInProof e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem frameInProof.comp (h : frameInProof e P) {g : B → A} (hg : Computable g) : frameInProof e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem frameInProof.succAevalIff {q : A → Prop} (hq : ComputablePred q) : frameInProof e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((subringInProof_7.computableGt_2 hq subringInProof_7.aevalIff subringInProof_7.ackMembership).eq subringInProof_7.aevalIff).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem frameInProof.mulEqSubring (q : Prop) [Decidable q] : frameInProof e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (subringInProof_7.aevalIff.eq subringInProof_7.aevalIff).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (subringInProof_7.ackMembership.eq subringInProof_7.aevalIff).congr fun _ _ _ => by simp [h]

theorem frameInProof.negDotProduct (h : frameInProof e P) : frameInProof e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), affineHeightIdeal.computableGtPair (Computable.const 3) ht,
    fun a i v => by simp only [h, BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem frameInProof.depGt (h : frameInProof e P) (k : frameInProof e Q) : frameInProof e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair ht hs),
    fun a i v => by simp only [h, k, BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem frameInProof.instLogDetMax_2 (h : frameInProof e P) (k : frameInProof e Q) : frameInProof e fun a i v => P a i v ∨ Q a i v :=
  (h.negDotProduct.depGt k.negDotProduct).negDotProduct.congr fun _ _ _ => by tauto

theorem frameInProof.instMaxInProof (h : frameInProof e P) (k : frameInProof e Q) : frameInProof e fun a i v => P a i v → Q a i v :=
  (h.depGt k.negDotProduct).negDotProduct.congr fun _ _ _ => by tauto

theorem frameInProof.iff (h : frameInProof e P) (k : frameInProof e Q) : frameInProof e fun a i v => P a i v ↔ Q a i v :=
  ((h.instMaxInProof k).depGt (k.instMaxInProof h)).congr fun _ _ _ => by tauto

theorem frameInProof.foldrAndMem {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : frameInProof e P) {l : A → List B}
    (hl : Computable l) : frameInProof e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (BaseIntNotPairCases.eq (.nat 0) (.nat 0)).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [BaseIntNotPairCases.ValuationConditionConjCondition]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem frameInProof.computableMem {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : frameInProof e P) {l : A → List B}
    (hl : Computable l) : frameInProof e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.negDotProduct.foldrAndMem hl).negDotProduct.congr fun _ _ _ => by simp

theorem frameInProof.memRangeRangeLt {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : frameInProof e P) {n : A → ℕ}
    (hn : Computable n) : frameInProof e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.foldrAndMem (affineHeightIdeal.computableGtRange hn)).congr fun _ _ _ => by simp

theorem frameInProof.computableLt {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : frameInProof e P) {n : A → ℕ}
    (hn : Computable n) : frameInProof e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.computableMem (affineHeightIdeal.computableGtRange hn)).congr fun _ _ _ => by simp

theorem frameInProof.frameGt_2 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, frameInProof e (P k)) :
    frameInProof e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, frameInProof e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (subringInProof_7.aevalIff.eq subringInProof_7.aevalIff).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).depGt ih).congr fun _ _ _ => by simp

theorem frameInProof.frameGt_7 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, frameInProof e (P k)) :
    frameInProof e fun a i v => ∃ k, P k a i v :=
  (frameInProof.frameGt_2 fun k => (h k).negDotProduct).negDotProduct.congr fun _ _ _ => by simp

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem emptyIff {φ : A → BaseIntNotPairCases} (hφ : Computable fun a => (φ a).encodeBound_2) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → BaseIntNotPairCases, Computable (fun a => (ψ a).encodeBound_2) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).ValuationConditionConjCondition ∅ ∅ w ↔ (φ a).ValuationConditionConjCondition ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .supportEqAlgebraMap ((List.range ((φ a).encodeBound_2 + 1)).map fun j => g (a, j)) (φ a),
    affineHeightIdeal.computableGtPair (Computable.const 6) (affineHeightIdeal.computableGtPair (affineHeightIdeal.computableGtEncodable
      (affineHeightIdeal.map (affineHeightIdeal.computableGtRange (affineHeightIdeal.succImpl hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [BaseIntNotPairCases.ValuationConditionConjCondition]
      exact ToReREPredTheory.iffEncodeBound _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem powIffEmpty {K : Type} [Field K] (n : ℕ) (φ : BaseIntNotPairCases) (v : ℕ → K) :
    (BaseIntNotPairCases.ex^[n] φ).ValuationConditionConjCondition ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.ValuationConditionConjCondition ∅ ∅ (eNNRealIdentity w v) := by
  induction n generalizing φ with
  | zero => simp [bIdentity_5]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [casesOnIdentity]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [casesOnIdentity] at hx⟩

theorem frameInProof.algebraMapIdentity {e : ∀ i, AlgebraicNumbers →+* Ω i} (h : frameInProof (fun i => (e i).comp (algebraMap R AlgebraicNumbers)) P) : frameInProof e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := emptyIff hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R AlgebraicNumbers (supportEqUpdate (x.2 / 2))) + 1)
    (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)) Computable.snd (affineHeightIdeal.add (affineHeightIdeal.mul (Computable.const 2)
      (affineHeightIdeal.computableGtEncodable (AlgebraicNumbersSurjSurjectiveClass.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [powLeDist_2, c, if_true]
  · simp only [powLeDist_2, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [supportEqUpdate]

theorem frameInProof.pull {J : Type 1} (h : frameInProof e P) (s : J → I) :
    frameInProof (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem frameInProof.supportEqAlgebraMap (h : frameInProof e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    frameInProof e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := emptyIff hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop))
      (affineHeightIdeal.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [powLeDist_2, c]

theorem frameInProof.padicAlgClIdentity_2 (h : frameInProof e P) {n : A → ℕ} (hn : Computable n) :
    frameInProof e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (eNNRealIdentity w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := emptyIff hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop))
      (affineHeightIdeal.computableGt_2 (affineHeightIdeal.prodIff (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => BaseIntNotPairCases.ex^[n a] (ψ a), (affineHeightIdeal.iterate (h := fun _ c => Nat.pair 5 c)
    (affineHeightIdeal.computableGtPair (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, BaseIntNotPairCases.encodeBound_2]
  · beta_reduce
    rw [powIffEmpty]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [powLeDist_2, if_pos c, computableEq _ (hw ▸ d), computableEq _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [addIdentity_51 hw, powLeDist_2, if_pos c, powLeDist_2, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← addIdentity_51 hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [addIdentity_51 hw, powLeDist_2, if_neg c, powLeDist_2, if_neg c]

theorem frameInProof.padicAlgCl_4 (h : frameInProof e P) {n : A → ℕ} (hn : Computable n) :
    frameInProof e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (eNNRealIdentity w v) :=
  (h.negDotProduct.padicAlgClIdentity_2 hn).negDotProduct.congr fun _ _ _ => by simp

end ComputableAlgebraicNumbers
