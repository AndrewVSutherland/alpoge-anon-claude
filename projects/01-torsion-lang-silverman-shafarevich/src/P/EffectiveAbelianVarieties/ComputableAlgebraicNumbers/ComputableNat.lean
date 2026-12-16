import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.EffectiveForm

namespace ComputableAlgebraicNumbers.OneLeValIffCasesOnTheory

abbrev computableInProof_133 (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev computableInProof_119 (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def submonoidInProof_9 (F : computableInProof_133 A) : Prop :=
  ∃ t : A → VarNatNegPairCases, Computable (fun a => (t a).encodeBound_2) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace submonoidInProof_9

variable {F G : computableInProof_133 A}

theorem of_eqImpl (h : submonoidInProof_9 F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : submonoidInProof_9 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : submonoidInProof_9 F) {g : B → A} (hg : Computable g) : submonoidInProof_9 fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem existsArithmeticAbelianHeights {i : A → ℕ} (hi : Computable i) : submonoidInProof_9 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), affineHeightIdeal.computableGtPair (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem contDiffAtEqFderiv_2 {i : A → ℕ} (hi : Computable i) : submonoidInProof_9 fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), affineHeightIdeal.computableGtPair (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : submonoidInProof_9 F) (h' : submonoidInProof_9 G) : submonoidInProof_9 fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 2) (affineHeightIdeal.computableGtPair ht hs),
    fun a Ω _ v => by simp only [h, h', VarNatNegPairCases.eval]⟩

theorem mul (h : submonoidInProof_9 F) (h' : submonoidInProof_9 G) : submonoidInProof_9 fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 3) (affineHeightIdeal.computableGtPair ht hs),
    fun a Ω _ v => by simp only [h, h', VarNatNegPairCases.eval]⟩

theorem existsCharZeroIsAlgClosed (h : submonoidInProof_9 F) : submonoidInProof_9 fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), affineHeightIdeal.computableGtPair (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, VarNatNegPairCases.eval]⟩

theorem fderivIdentity (h : submonoidInProof_9 F) : submonoidInProof_9 fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), affineHeightIdeal.computableGtPair (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, VarNatNegPairCases.eval]⟩

theorem intermediateFieldGt (h : submonoidInProof_9 F) (h' : submonoidInProof_9 G) : submonoidInProof_9 fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.existsCharZeroIsAlgClosed).of_eqImpl fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem evalLePow (h : submonoidInProof_9 F) (h' : submonoidInProof_9 G) : submonoidInProof_9 fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.fderivIdentity).of_eqImpl fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem aevalIff : submonoidInProof_9 fun (_ : A) Ω _ _ => (0 : Ω) :=
  (contDiffAtEqFderiv_2 (Computable.const 0)).of_eqImpl fun _ _ _ _ => Nat.cast_zero

theorem ackMembership : submonoidInProof_9 fun (_ : A) Ω _ _ => (1 : Ω) :=
  (contDiffAtEqFderiv_2 (Computable.const 1)).of_eqImpl fun _ _ _ _ => Nat.cast_one

theorem instRangeSum {F : computableInProof_133 (A × B)} (h : submonoidInProof_9 F) {l : A → List B} (hl : Computable l) :
    submonoidInProof_9 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (VarNatNegPairCases.nat 0).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 2) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [VarNatNegPairCases.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem prodGt_6 {F : computableInProof_133 (A × B)} (h : submonoidInProof_9 F) {l : A → List B} (hl : Computable l) :
    submonoidInProof_9 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).encodeBound_2 s))
      (s := fun _ => (VarNatNegPairCases.nat 1).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 3) (affineHeightIdeal.computableGtPair
        (ht.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [VarNatNegPairCases.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : submonoidInProof_9 F) {n : A → ℕ} (hn : Computable n) : submonoidInProof_9 fun a Ω _ v => F a Ω v ^ n a :=
  (prodGt_6 (h.comp (Computable.fst (β := ℕ))) (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ _ => by simp

theorem submonoidGtRange {F : A → computableInProof_133 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : submonoidInProof_9 fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    submonoidInProof_9 fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (instRangeSum h (affineHeightIdeal.computableGtRange hn)).of_eqImpl fun _ _ _ _ => rfl

theorem submonoidGtSum {ι : Type} [Fintype ι] {F : ι → computableInProof_133 A} (h : ∀ i, submonoidInProof_9 (F i)) :
    submonoidInProof_9 fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, submonoidInProof_9 fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact aevalIff
  | insert i s hi ih => exact ((h i).add ih).of_eqImpl fun _ _ _ _ => by rw [Finset.sum_insert hi]

end submonoidInProof_9

def ContainsSpecialLinearCardCondition_3 (R : computableInProof_119 A) : Prop :=
  ∃ φ : A → BaseIntNotPairCases, Computable (fun a => (φ a).encodeBound_2) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).ValuationConditionConjCondition P O v

namespace ContainsSpecialLinearCardCondition_3

variable {F G : computableInProof_133 A} {R S : computableInProof_119 A}

theorem computableInProof_5 (h : ContainsSpecialLinearCardCondition_3 R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : ContainsSpecialLinearCardCondition_3 S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : submonoidInProof_9 F) (h' : submonoidInProof_9 G) : ContainsSpecialLinearCardCondition_3 fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), affineHeightIdeal.computableGtPair (Computable.const 0) (affineHeightIdeal.computableGtPair ht hs),
    fun a Ω _ P O v => by simp only [h, h', BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem algebraMapIdentity (h : submonoidInProof_9 F) : ContainsSpecialLinearCardCondition_3 fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), affineHeightIdeal.computableGtPair (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem int (h : submonoidInProof_9 F) : ContainsSpecialLinearCardCondition_3 fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), affineHeightIdeal.computableGtPair (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem negDotProduct (h : ContainsSpecialLinearCardCondition_3 R) : ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), affineHeightIdeal.computableGtPair (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem depGt (h : ContainsSpecialLinearCardCondition_3 R) (h' : ContainsSpecialLinearCardCondition_3 S) : ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', BaseIntNotPairCases.ValuationConditionConjCondition]⟩

theorem instLogDetMax_2 (h : ContainsSpecialLinearCardCondition_3 R) (h' : ContainsSpecialLinearCardCondition_3 S) : ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.negDotProduct.depGt h'.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ _ _ => by tauto

theorem instMaxInProof (h : ContainsSpecialLinearCardCondition_3 R) (h' : ContainsSpecialLinearCardCondition_3 S) : ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.depGt h'.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), affineHeightIdeal.computableGtPair (affineHeightIdeal.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem subsingletonElimGt_3 {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.computableInProof_5 fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.computableInProof_5 fun a Ω _ P O v => ?_))).computableInProof_5 fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem memRangeRangeLt {R : A → computableInProof_119 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : ContainsSpecialLinearCardCondition_3 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (affineHeightIdeal.foldr (affineHeightIdeal.computableGtRange hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).encodeBound_2 s))
      (s := fun _ => (BaseIntNotPairCases.eq (.nat 0) (.nat 0)).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair
        (hφ.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [BaseIntNotPairCases.ValuationConditionConjCondition]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem computableLt {R : A → computableInProof_119 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : ContainsSpecialLinearCardCondition_3 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (memRangeRangeLt (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.negDotProduct).negDotProduct.computableInProof_5 (by simp)

theorem ofFiniteUnivGt {I : Type} [Finite I] {R : I → computableInProof_119 A} (h : ∀ i, ContainsSpecialLinearCardCondition_3 (R i)) :
    ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, ContainsSpecialLinearCardCondition_3 fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).computableInProof_5 (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq submonoidInProof_9.aevalIff submonoidInProof_9.aevalIff).computableInProof_5 (by simp)
  | insert i s _ ih => exact ((h i).depGt ih).computableInProof_5 (by simp)

end ContainsSpecialLinearCardCondition_3

macro "valuationLtOne" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine submonoidInProof_9.existsArithmeticAbelianHeights ?_
    | refine submonoidInProof_9.mul ?_ ?_
    | refine submonoidInProof_9.add ?_ ?_
    | refine submonoidInProof_9.pow ?_ ?_
    | refine submonoidInProof_9.evalLePow ?_ ?_
    | refine submonoidInProof_9.existsCharZeroIsAlgClosed ?_
    | refine submonoidInProof_9.fderivIdentity ?_
    | exact submonoidInProof_9.aevalIff
    | exact submonoidInProof_9.ackMembership
    | refine submonoidInProof_9.contDiffAtEqFderiv_2 ?_
    | refine submonoidInProof_9.submonoidGtRange ?_ ?_
    | refine submonoidInProof_9.submonoidGtSum fun _ => ?_
    | refine ContainsSpecialLinearCardCondition_3.depGt ?_ ?_
    | refine ContainsSpecialLinearCardCondition_3.instLogDetMax_2 ?_ ?_
    | refine ContainsSpecialLinearCardCondition_3.negDotProduct ?_
    | refine ContainsSpecialLinearCardCondition_3.eq ?_ ?_
    | refine ContainsSpecialLinearCardCondition_3.algebraMapIdentity ?_
    | refine ContainsSpecialLinearCardCondition_3.int ?_
    | refine ContainsSpecialLinearCardCondition_3.ex ?_
    | refine ContainsSpecialLinearCardCondition_3.subsingletonElimGt_3 ?_
    | refine ContainsSpecialLinearCardCondition_3.instMaxInProof ?_ ?_
    | refine ContainsSpecialLinearCardCondition_3.memRangeRangeLt ?_ ?_
    | refine ContainsSpecialLinearCardCondition_3.computableLt ?_ ?_
    | refine ContainsSpecialLinearCardCondition_3.ofFiniteUnivGt fun _ => ?_)))

def submoduleInProof_66 (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem submoduleInProof_296 : ContainsSpecialLinearCardCondition_3 submoduleInProof_66 := by
  unfold submoduleInProof_66
  valuationLtOne

end ComputableAlgebraicNumbers.OneLeValIffCasesOnTheory
