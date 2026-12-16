import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Sound2

namespace ComputableAlgebraicNumbers.ToReREPredTheory

set_option linter.unusedSimpArgs false in
theorem isAdicCompleteIdeal_3 {axImpl : ℕ → BaseIntNotPairCases} {φ : BaseIntNotPairCases} {τ : U → Prop}
    (h : ∀ k, submoduleResidueField (fun n => (axImpl n).encodeBound_2) φ.encodeBound_2 k → IsSaturatedImpl τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (axImpl n).ValuationConditionConjCondition P O v) ∧
      ¬ φ.ValuationConditionConjCondition P O fun _ => 0 := by
  have : Nonempty VarNatNegPairCases := ⟨.nat 0⟩
  have : Nonempty BaseIntNotPairCases := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := closedIffMvPolynomial.1 h
  simp only [baseVarIntVar, pairGetD, pairInProof_7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iffIsSaturated, isSaturatedIffFalse, isSaturatedIff_2, iffIsSaturated_2, mvPolynomialInProof, k1Impl, k2Impl, k3, k4, k5, pairIdentity, pairEqBase, pairEqInt, f3Impl, f4, f5, pairIdentity_2, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, e3Impl, c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg, r1, r2, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2, baseInProof_4, hENNRealIdentity_3, hENNRealIdentity_11⟩ := h1
  obtain ⟨t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := h2
  obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, e3Impl _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => c3Impl _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => ofNatCond _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (addBound a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (zMod_4 a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (hboundaryEq a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (hideal a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (baseInProof_2 a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 baseInProof_4)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (hENNRealIdentity_3 a b c))
    ⟨ι Z, ι E, fun h => hENNRealIdentity_11 ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (analyticAtIdentity 0 (VarNatNegPairCases.nat n).encodeBound_2 e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (t3Impl n e)
  have ht : ∀ (s : VarNatNegPairCases) e, ι (analyticAtIdentity 0 s.encodeBound_2 e) = s.eval (powLeDist_2 ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [VarNatNegPairCases.eval, ← ha, ← hb]
      exact (q _ _).2 (univPiFinset a b e)
    | mul a b ha hb =>
      rw [VarNatNegPairCases.eval, ← ha, ← hb]
      exact (q _ _).2 (ltOfLeOfNeSubAddCancel a b e)
    | neg a ha =>
      rw [VarNatNegPairCases.eval, ← ha]
      exact (q _ _).2 (powBoundInProof_10 a e)
    | inv a ha =>
      rw [VarNatNegPairCases.eval, ← ha]
      exact (q _ _).2 (submoduleIffSubalgebra a e)
  let P : Set Ω := ι '' {x | τ (baseVarInProof x)}
  let O : Set Ω := ι '' {x | τ (intVar x)}
  have p : ∀ x, ι x ∈ P ↔ τ (baseVarInProof x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => ofNatCond_2 y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (intVar x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => dvdRflAlg y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : BaseIntNotPairCases) e, τ (ψ.encodeBound_2, e) ↔ ψ.ValuationConditionConjCondition P O (powLeDist_2 ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [BaseIntNotPairCases.ValuationConditionConjCondition, ← ht, ← ht, q]
      exact ⟨b1Impl a b e, b2Impl a b e⟩
    | base a =>
      intro e
      rw [BaseIntNotPairCases.ValuationConditionConjCondition, ← ht, p]
      exact ⟨b3Impl a e, b4Impl a e⟩
    | int a =>
      intro e
      rw [BaseIntNotPairCases.ValuationConditionConjCondition, ← ht, o]
      exact ⟨pointSubmoduleLePow a e, phiInProof a e⟩
    | not a ha =>
      intro e
      rw [BaseIntNotPairCases.ValuationConditionConjCondition, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [BaseIntNotPairCases.ValuationConditionConjCondition, ← ha, ← hb]
      exact ⟨fun h => ⟨continuousLinearMapInProof a b e h, subgroupInProof_2 a b e h⟩, fun h => decayLog a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, casesOnIdentity_2 ι _ e ▸ (ha _).1 (impLieMem a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact liftExistsNatGe a x e ((ha (x :: e.1, e.2)).2 (casesOnIdentity_2 ι x e ▸ hx))
    | supportEqAlgebraMap l a ha =>
      intro e
      rw [BaseIntNotPairCases.ValuationConditionConjCondition, ← getDIdentity, ← ha]
      exact ⟨subDep_3 a l e, finrankPosTransLe a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (iffEncodeBound _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((axImpl n).encodeBound_2 + 1)).map u, 0)))
  rw [powLeDist_2, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {axImpl : ℕ × ℕ → BaseIntNotPairCases} (h : Computable fun x => (axImpl x).encodeBound_2) :
    REPred fun x : ℕ × ℕ => ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (axImpl (x.1, n)).ValuationConditionConjCondition P O v) → φ.ValuationConditionConjCondition P O fun _ => 0 := by
  refine (OptionToListOptionSomeIffTheory.rEPredGt (affineHeightIdeal.computablePredGt computablePredEqC Computable.snd).to_re (rEPredIsSaturated
    (C := fun x : ℕ × ℕ => submoduleResidueField (fun n => (axImpl (x.1, n)).encodeBound_2) x.2) (rEPredGt_8 h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := isAdicCompleteIdeal_3 h2
    exact h4 (h1 Ω P O h3)

end ComputableAlgebraicNumbers.ToReREPredTheory

namespace ComputableAlgebraicNumbers

theorem computablePredEqC_3 : ComputablePred fun c : ℕ => ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = c := by
  exact ToReREPredTheory.computablePredEqC

theorem injectiveInProof_28 : Function.Injective BaseIntNotPairCases.encodeBound_2 := by
  exact fun _ _ => BaseIntNotPairCases.injectiveEncodeBound

theorem zeroGt_4 {axImpl : ℕ × ℕ → BaseIntNotPairCases} (h : Computable fun x => (axImpl x).encodeBound_2) :
    REPred fun x : ℕ × ℕ => ∃ φ : BaseIntNotPairCases, φ.encodeBound_2 = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (axImpl (x.1, n)).ValuationConditionConjCondition P O v) → φ.ValuationConditionConjCondition P O fun _ => 0 := by
  exact ToReREPredTheory.valid h

end ComputableAlgebraicNumbers
