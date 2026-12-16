import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.EffectiveForm

namespace ComputableAlgebraicNumbers

abbrev primePadicAlgCl_3 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev primePadicAlgCl (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem VarNatNegPairCases.injectiveEncodeBound : ∀ {a b : VarNatNegPairCases}, a.encodeBound_2 = b.encodeBound_2 → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [VarNatNegPairCases.encodeBound_2]
  | nat i => intro b h; cases b <;> simp_all [VarNatNegPairCases.encodeBound_2]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [VarNatNegPairCases.encodeBound_2] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [VarNatNegPairCases.encodeBound_2] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [VarNatNegPairCases.encodeBound_2] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [VarNatNegPairCases.encodeBound_2] at h
    rw [ih h]

theorem BaseIntNotPairCases.injectiveEncodeBound : ∀ {a b : BaseIntNotPairCases}, a.encodeBound_2 = b.encodeBound_2 → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [VarNatNegPairCases.injectiveEncodeBound h.1, VarNatNegPairCases.injectiveEncodeBound h.2]
  | base a =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [VarNatNegPairCases.injectiveEncodeBound h]
  | int a =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [VarNatNegPairCases.injectiveEncodeBound h]
  | not a ih =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [ih h]
  | supportEqAlgebraMap l a ih =>
    intro b h; cases b <;> simp [BaseIntNotPairCases.encodeBound_2] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def ComputableEncodeBoundCondition_2 (F : primePadicAlgCl A) : Prop :=
  ∃ t : A → VarNatNegPairCases, Computable (fun a => (t a).encodeBound_2) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace ComputableEncodeBoundCondition_2

variable {F G : primePadicAlgCl A}

theorem of_eqImpl (h : ComputableEncodeBoundCondition_2 F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : ComputableEncodeBoundCondition_2 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : ComputableEncodeBoundCondition_2 F) {g : B → A} (hg : Computable g) : ComputableEncodeBoundCondition_2 fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem existsArithmeticAbelianHeights {i : A → ℕ} (hi : Computable i) : ComputableEncodeBoundCondition_2 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), affineHeightIdeal.computableGtPair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem contDiffAtEqFderiv_2 {i : A → ℕ} (hi : Computable i) : ComputableEncodeBoundCondition_2 fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), affineHeightIdeal.computableGtPair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : ComputableEncodeBoundCondition_2 F) (h' : ComputableEncodeBoundCondition_2 G) : ComputableEncodeBoundCondition_2 fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 2) (affineHeightIdeal.computableGtPair ht hs),
    fun a p _ v => by simp only [h, h', VarNatNegPairCases.eval]⟩

theorem mul (h : ComputableEncodeBoundCondition_2 F) (h' : ComputableEncodeBoundCondition_2 G) : ComputableEncodeBoundCondition_2 fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 3) (affineHeightIdeal.computableGtPair ht hs),
    fun a p _ v => by simp only [h, h', VarNatNegPairCases.eval]⟩

theorem existsCharZeroIsAlgClosed (h : ComputableEncodeBoundCondition_2 F) : ComputableEncodeBoundCondition_2 fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), affineHeightIdeal.computableGtPair (Computable.const 4) ht,
    fun a p _ v => by simp only [h, VarNatNegPairCases.eval]⟩

theorem fderivIdentity (h : ComputableEncodeBoundCondition_2 F) : ComputableEncodeBoundCondition_2 fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), affineHeightIdeal.computableGtPair (Computable.const 5) ht,
    fun a p _ v => by simp only [h, VarNatNegPairCases.eval]⟩

theorem intermediateFieldGt (h : ComputableEncodeBoundCondition_2 F) (h' : ComputableEncodeBoundCondition_2 G) : ComputableEncodeBoundCondition_2 fun a p _ v => F a p v - G a p v :=
  (h.add h'.existsCharZeroIsAlgClosed).of_eqImpl fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem evalLePow (h : ComputableEncodeBoundCondition_2 F) (h' : ComputableEncodeBoundCondition_2 G) : ComputableEncodeBoundCondition_2 fun a p _ v => F a p v / G a p v :=
  (h.mul h'.fderivIdentity).of_eqImpl fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem aevalIff : ComputableEncodeBoundCondition_2 fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (contDiffAtEqFderiv_2 (Computable.const 0)).of_eqImpl fun _ _ _ _ => Nat.cast_zero

theorem ackMembership : ComputableEncodeBoundCondition_2 fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (contDiffAtEqFderiv_2 (Computable.const 1)).of_eqImpl fun _ _ _ _ => Nat.cast_one

theorem ofNatGt (n : ℕ) [n.AtLeastTwo] : ComputableEncodeBoundCondition_2 fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  contDiffAtEqFderiv_2 (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : ComputableEncodeBoundCondition_2 fun a p _ _ => (i a : PadicAlgCl p) :=
  ((contDiffAtEqFderiv_2 (affineHeightIdeal.computableGtToNat hi)).intermediateFieldGt (contDiffAtEqFderiv_2 (affineHeightIdeal.computableGtToNat (affineHeightIdeal.computableGt_15 hi)))).of_eqImpl fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem computableGt_2 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : ComputableEncodeBoundCondition_2 F) (h' : ComputableEncodeBoundCondition_2 G) :
    ComputableEncodeBoundCondition_2 fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (affineHeightIdeal.computableGt_2 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem instRangeSum {F : primePadicAlgCl (A × B)} (h : ComputableEncodeBoundCondition_2 F) {l : A → List B} (hl : Computable l) :
    ComputableEncodeBoundCondition_2 fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (VarNatNegPairCases.nat 0).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 2) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [VarNatNegPairCases.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem prodGt_6 {F : primePadicAlgCl (A × B)} (h : ComputableEncodeBoundCondition_2 F) {l : A → List B} (hl : Computable l) :
    ComputableEncodeBoundCondition_2 fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (VarNatNegPairCases.nat 1).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 3) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [VarNatNegPairCases.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : ComputableEncodeBoundCondition_2 F) {n : A → ℕ} (hn : Computable n) : ComputableEncodeBoundCondition_2 fun a p _ v => F a p v ^ n a :=
  (prodGt_6 (h.comp (Computable.fst (β := ℕ))) (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ _ => by simp

theorem submonoidGtRange {F : primePadicAlgCl (A × ℕ)} (h : ComputableEncodeBoundCondition_2 F) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition_2 fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (instRangeSum h (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ _ => rfl

theorem submonoidGtSum {ι : Type} [Fintype ι] {F : ι → primePadicAlgCl A} (h : ∀ i, ComputableEncodeBoundCondition_2 (F i)) :
    ComputableEncodeBoundCondition_2 fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, ComputableEncodeBoundCondition_2 fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact aevalIff
  | insert i s hi ih => exact ((h i).add ih).of_eqImpl fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem matrixGtProd {ι : Type} [Fintype ι] {F : ι → primePadicAlgCl A} (h : ∀ i, ComputableEncodeBoundCondition_2 (F i)) :
    ComputableEncodeBoundCondition_2 fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, ComputableEncodeBoundCondition_2 fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ackMembership
  | insert i s hi ih => exact ((h i).mul ih).of_eqImpl fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : ComputableEncodeBoundCondition_2 F) (h' : ComputableEncodeBoundCondition_2 G) : ComputableEncodeBoundCondition fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 0) (affineHeightIdeal.computableGtPair ht hs),
    fun a p _ v => by simp only [h, h', BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem algebraMapIdentity (h : ComputableEncodeBoundCondition_2 F) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), affineHeightIdeal.computableGtPair (Computable.const 1) ht,
    fun a p _ v => by simp only [h, BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem algebraMapIdentity_167 (h : ComputableEncodeBoundCondition_2 F) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), affineHeightIdeal.computableGtPair (Computable.const 2) ht,
    fun a p _ v => by simp only [h, BaseIntNotPairCases.IsSaturatedImpl]⟩

end ComputableEncodeBoundCondition_2

end ComputableAlgebraicNumbers
