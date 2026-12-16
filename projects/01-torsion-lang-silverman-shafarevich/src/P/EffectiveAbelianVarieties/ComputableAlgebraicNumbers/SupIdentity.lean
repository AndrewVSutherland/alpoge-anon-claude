import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PadicAlgClComputable

namespace ComputableAlgebraicNumbers.IdComputablePredTheory

open affineHeightIdeal

theorem evalIdentity_37 {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : VarNatNegPairCases) :
    (∀ i ≤ t.encodeBound_2, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [VarNatNegPairCases.eval, VarNatNegPairCases.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [VarNatNegPairCases.eval, VarNatNegPairCases.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [VarNatNegPairCases.eval, VarNatNegPairCases.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [VarNatNegPairCases.eval, VarNatNegPairCases.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem getDLeEncodable (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem isSaturatedIff {p : ℕ} [Fact p.Prime] (φ : BaseIntNotPairCases) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.encodeBound_2, v i = w i) → (φ.IsSaturatedImpl p v ↔ φ.IsSaturatedImpl p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [BaseIntNotPairCases.IsSaturatedImpl, BaseIntNotPairCases.IsSaturatedImpl, evalIdentity_37 a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      evalIdentity_37 b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [BaseIntNotPairCases.IsSaturatedImpl, BaseIntNotPairCases.IsSaturatedImpl, evalIdentity_37 a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [BaseIntNotPairCases.IsSaturatedImpl, BaseIntNotPairCases.IsSaturatedImpl, evalIdentity_37 a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | supportEqAlgebraMap k a ha =>
    exact fun h => ha fun i _ => h _ ((getDLeEncodable k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : primePadicAlgCl_3 A}

theorem computablePredGtPrime_8 (h : ComputablePredPrimeCondition) (hP : ComputableEncodeBoundCondition P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (computablePredGt h (g := fun x : ℕ × A => (x.1, (φ x.2).encodeBound_2))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (BaseIntNotPairCases.injectiveEncodeBound e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem computablePredGtPrime_3 (h : ComputablePredPrimeCondition) (hP : ComputableEncodeBoundCondition P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (computablePredGtPrime_8 h (hP.padicAlgClIdentity_2 (succImpl hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, hvImpl⟩ => ⟨(List.range (φ x.2).encodeBound_2.succ).map v, by simp, ?_⟩⟩
  rw [h'] at hvImpl ⊢
  refine (isSaturatedIff _ fun i hi => ?_).2 hvImpl
  rw [computableEq _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem existsMvPolynomialAeval_3 (h : ComputablePredPrimeCondition) :
    ComputableEncodeBoundCondition fun (c : ℕ) p _ v => ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = c ∧ φ.IsSaturatedImpl p v := by
  classical
  have hvImpl : ComputablePred fun c : ℕ => ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = c := by
    refine (computablePredGt_5 (computablePredGt h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (computablePredGt h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [BaseIntNotPairCases.encodeBound_2] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.IsSaturatedImpl 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = c then h.choose else .eq (.nat 0) (.nat 1),
    (computableGt_2 hvImpl id' (const (BaseIntNotPairCases.eq (.nat 0) (.nat 1)).encodeBound_2)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => BaseIntNotPairCases.injectiveEncodeBound (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [BaseIntNotPairCases.IsSaturatedImpl, VarNatNegPairCases.eval])

noncomputable def supIdentity (p : ℕ) [Fact p.Prime] : AlgebraicNumbers →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p)

end ComputableAlgebraicNumbers.IdComputablePredTheory
