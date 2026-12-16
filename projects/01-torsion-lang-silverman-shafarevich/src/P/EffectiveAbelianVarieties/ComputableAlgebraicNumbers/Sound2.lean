import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PairVar
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PadicAlgClComputable2

namespace ComputableAlgebraicNumbers.ToReREPredTheory

theorem bIdentity_2 {b t b' t' : ℕ} {e e' : padicAlgCl} (h : analyticAtIdentity b t e = analyticAtIdentity b' t' e') :
    b = b' ∧ t = t' ∧ e = e' := by
  simp only [analyticAtIdentity, Nat.add_right_cancel_iff, Nat.pair_eq_pair, Encodable.encode_inj] at h
  exact ⟨h.1.1, h.1.2, Prod.ext h.2.1 h.2.2⟩

theorem getDStrictBound (b t : ℕ) (e : padicAlgCl) (i : ℕ) : e.1.getD i e.2 < analyticAtIdentity b t e := by
  refine Nat.lt_succ_of_le (le_trans ?_ (Nat.right_le_pair _ _))
  by_cases h : i < e.1.length
  · refine le_trans ?_ ((IdComputablePredTheory.getDLeEncodable e.1 i).trans (Nat.left_le_pair _ _))
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    exact Nat.right_le_pair _ _

variable {Ω : Type} [Field Ω] (P O : Set Ω)

theorem valuationIdentity_17 : ∃ ι : ℕ → Ω, (∀ (s : VarNatNegPairCases) e, ι (analyticAtIdentity 0 s.encodeBound_2 e) = s.eval (powLeDist_2 ι e)) ∧
    ∀ (φ : BaseIntNotPairCases) e, (∃ x, φ.ValuationConditionConjCondition P O fun i => Nat.casesOn i x (powLeDist_2 ι e)) →
      φ.ValuationConditionConjCondition P O fun i => Nat.casesOn i (ι (analyticAtIdentity 1 φ.encodeBound_2 e)) (powLeDist_2 ι e) := by
  classical
  have : Inhabited Ω := ⟨0⟩
  obtain ⟨ι, h⟩ := existsStrongRecDefault (X := Ω) (fun n f =>
    if h : ∃ y : VarNatNegPairCases × padicAlgCl, n = analyticAtIdentity 0 y.1.encodeBound_2 y.2 then h.choose.1.eval (powLeDist_2 f h.choose.2) else
    if h : ∃ y : BaseIntNotPairCases × padicAlgCl, n = analyticAtIdentity 1 y.1.encodeBound_2 y.2 then Classical.epsilon fun x =>
      h.choose.1.ValuationConditionConjCondition P O fun i => Nat.casesOn i x (powLeDist_2 f h.choose.2) else 0) (by
      intro n f g H
      have key : ∀ b t e, n = analyticAtIdentity b t e → powLeDist_2 f e = powLeDist_2 g e := fun b t e hn =>
        funext fun i => H _ (hn ▸ getDStrictBound b t e i)
      split_ifs with h1 h2
      · rw [key _ _ _ h1.choose_spec]
      · rw [key _ _ _ h2.choose_spec]
      · rfl)
  refine ⟨ι, fun s e => ?_, fun φ e H => ?_⟩
  · have h1 : ∃ y : VarNatNegPairCases × padicAlgCl, analyticAtIdentity 0 s.encodeBound_2 e = analyticAtIdentity 0 y.1.encodeBound_2 y.2 := ⟨(s, e), rfl⟩
    obtain ⟨-, a, b⟩ := bIdentity_2 h1.choose_spec
    rw [h, dif_pos h1, ← b, ← VarNatNegPairCases.injectiveEncodeBound a]
  · have h1 : ∃ y : BaseIntNotPairCases × padicAlgCl, analyticAtIdentity 1 φ.encodeBound_2 e = analyticAtIdentity 1 y.1.encodeBound_2 y.2 := ⟨(φ, e), rfl⟩
    obtain ⟨-, a, b⟩ := bIdentity_2 h1.choose_spec
    rw [h (analyticAtIdentity 1 φ.encodeBound_2 e), dif_neg fun ⟨_, h2⟩ => one_ne_zero (bIdentity_2 h2).1, dif_pos h1, ← b,
      ← BaseIntNotPairCases.injectiveEncodeBound a]
    exact Classical.epsilon_spec H

set_option linter.unusedSimpArgs false in
theorem sound {axImpl : ℕ → BaseIntNotPairCases} {φ : BaseIntNotPairCases} (h1 : ∀ n v, (axImpl n).ValuationConditionConjCondition P O v)
    (h2 : ¬ φ.ValuationConditionConjCondition P O fun _ => 0) :
    ∃ τ, ∀ k, submoduleResidueField (fun n => (axImpl n).encodeBound_2) φ.encodeBound_2 k → IsSaturatedImpl τ k := by
  obtain ⟨ι, a, b⟩ := valuationIdentity_17 P O
  let τ : U → Prop := fun u => ∃ ψ : BaseIntNotPairCases, ψ.encodeBound_2 = u.1 ∧ ψ.ValuationConditionConjCondition P O (powLeDist_2 ι u.2)
  have t : ∀ (ψ : BaseIntNotPairCases) e, τ (ψ.encodeBound_2, e) ↔ ψ.ValuationConditionConjCondition P O (powLeDist_2 ι e) := fun ψ e =>
    ⟨fun ⟨_, h, h'⟩ => BaseIntNotPairCases.injectiveEncodeBound h ▸ h', fun h => ⟨ψ, rfl, h⟩⟩
  have q : ∀ x y, τ (Q x y) ↔ ι x = ι y := fun x y => t _ _
  have p : ∀ x, τ (baseVarInProof x) ↔ ι x ∈ P := fun x => t _ _
  have o : ∀ x, τ (intVar x) ↔ ι x ∈ O := fun x => t _ _
  have a1 : ∀ x y, ι (A x y) = ι x + ι y := fun x y => a _ _
  have a2 : ∀ x y, ι (M x y) = ι x * ι y := fun x y => a _ _
  have a3 : ∀ x, ι (N x) = -ι x := fun x => a _ _
  have a4Impl : ∀ x, ι (I x) = (ι x)⁻¹ := fun x => a _ _
  have ackBound_2 : ι Z = 0 := (a _ _).trans Nat.cast_zero
  have ackBound_3 : ι E = 1 := (a _ _).trans Nat.cast_one
  refine ⟨τ, closedIffMvPolynomial.2 ⟨fun x y z w => ?_, fun s s' x e => ?_, fun ψ χ x l e => ?_,
    fun n e => (t _ _).2 (h1 n _), fun h => h2 ?_⟩⟩
  · simp only [baseVarIntVar, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iffIsSaturated, isSaturatedIffFalse, isSaturatedIff_2, iffIsSaturated_2, mvPolynomialInProof, k1Impl, k2Impl, k3, k4, k5, pairIdentity, pairEqBase, pairEqInt, f3Impl, f4, f5, pairIdentity_2, q, p, o, a1, a2, a3, a4Impl, ackBound_2, ackBound_3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [pairGetD, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iffIsSaturated, isSaturatedIffFalse, isSaturatedIff_2, iffIsSaturated_2, mvPolynomialInProof, k1Impl, k2Impl, k3, k4, k5, pairIdentity, pairEqBase, pairEqInt, f3Impl, f4, f5, pairIdentity_2, q, p, o, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a, t,
      VarNatNegPairCases.eval, BaseIntNotPairCases.ValuationConditionConjCondition]
    simp [powLeDist_2]
  · simp only [pairInProof_7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      iffIsSaturated, isSaturatedIffFalse, isSaturatedIff_2, iffIsSaturated_2, mvPolynomialInProof, k1Impl, k2Impl, k3, k4, k5, pairIdentity, pairEqBase, pairEqInt, f3Impl, f4, f5, pairIdentity_2, t, BaseIntNotPairCases.ValuationConditionConjCondition, casesOnIdentity_2, getDIdentity]
    exact ⟨fun h h' => h h', fun h => h, fun h => h.1, fun h => h.2, fun h h' => ⟨h, h'⟩,
      fun h => ⟨_, h⟩, b ψ e, id, id⟩
  · have : powLeDist_2 ι ([], Z) = fun _ => 0 := funext fun _ => ackBound_2
    rwa [t, this] at h

end ComputableAlgebraicNumbers.ToReREPredTheory
