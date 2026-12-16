import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

namespace OptionMapPairLtPairRightTheory

theorem expBound_13 {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem subLeSubLeftMulLeMulOfNonnegRight (IsDomainHenselianLocalRingCondition : MonoMonicConditionCharZeroProjData) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : ElimInrCondition_2 r x m n N) :
    ElimInrCondition_2 r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (IsDomainHenselianLocalRingCondition.mono h)⟩

theorem notAvoidCountableEmpty (leRflLtPowSelf : TopCondition_2) (CardBoxCondition : AlgebraMapValGtCondition) (SubalgebraLocCondition : MvPolynomialNatDegreeCondition_2) {E : List SearchProcedure} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), FunctionFieldCurves.ElimInrCondition L τ → ∀ x, Proj E r x → IntermediateFieldSubmoduleRangeData r x →
      valGt L τ (fun i : Fin r => x (2 * i + 1)) ≤ valGt L τ fun i : Fin r => x (2 * i)) : ¬SearchProcedureEncodeCondition_2 E r n N := by
  rintro ⟨γ, p, -, ⟨t0, ht0Impl⟩, hallImpl⟩
  obtain ⟨τ, -, hτ⟩ := leRflLtPowSelf.avoid ℕ γ ∅ Set.countable_empty
  have hNeInProof : p.val (logGtRec τ γ) ≠ 0 := fun h0 => hτ ((leRflLtPowSelf.relation γ τ).2 ⟨p, h0, t0, ht0Impl⟩)
  obtain ⟨x, hpx, hLogLeLx, hnx⟩ := hallImpl τ hNeInProof
  obtain ⟨L, hB, hγ⟩ := SubalgebraLocCondition γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have hSqrtIdentity_3 : MonicConditionCondition r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx hLogLeLx) (not_le.2 (CardBoxCondition L ℂ τ hB r n N x _ hLogLeLx hSqrtIdentity_3))

end OptionMapPairLtPairRightTheory

open OptionMapPairLtPairRightTheory in
theorem searchProcedureProj : TopConditionCondition_3 := by
  intro T leRflLtPowSelf SL C AevalIffMatrixCondition IsDomainHenselianLocalRingCondition CardBoxCondition SubalgebraLocCondition IntermediateFieldLeAntisymmIffClass Ei
  let S : (List SearchProcedure × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬IntermediateFieldSubmoduleRangeData q.1.2.1 x ∨
    ElimInrCondition_2 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      SearchProcedureEncodeCondition_2 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have existsIsUnitFactorial_2 : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have filterIdentity : Primrec fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hvImpl : Computable fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : ComputableEncodeBoundCondition fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.parInProof_3.comp IntermediateFieldLeAntisymmIffClass.proj (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp hvImpl
  have h2 : ComputableEncodeBoundCondition fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) x => IntermediateFieldSubmoduleRangeData q.1.2.1 x :=
    T.parInProof_3.comp IntermediateFieldLeAntisymmIffClass.inrInProof_2 (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp hvImpl
  have h3 : ComputableEncodeBoundCondition fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) x =>
      ElimInrCondition_2 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.parInProof_3.comp IntermediateFieldLeAntisymmIffClass.pos (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair existsIsUnitFactorial_2 filterIdentity))).to_comp hvImpl
  have h4 : ComputableEncodeBoundCondition fun (q : (List SearchProcedure × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      SearchProcedureEncodeCondition_2 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.parInProof_3.comp IntermediateFieldLeAntisymmIffClass.hSearchProcedureGt (v := fun p : ((List SearchProcedure × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List SearchProcedure × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair existsIsUnitFactorial_2 filterIdentity))).to_comp hvImpl
  have hS : ComputableEncodeBoundCondition S :=
    T.parInProof_3.or (C _ _ h1) (T.parInProof_3.or (C _ _ h2) (T.parInProof_3.or h3 h4))
  have coeffInProof_52 : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : IntermediateFieldSubmoduleRangeData a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨inlInr_2, inlInr, hInlInrSearchProcedure⟩ := AevalIffMatrixCondition (List SearchProcedure × ℕ × ℕ) S hS coeffInProof_52
  let submoduleMatrix : ℕ → ℕ := fun k => ((decode₂ (List SearchProcedure × ℕ × ℕ) k).map inlInr_2).getD 0
  have hN1 : Computable submoduleMatrix :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (inlInr.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), submoduleMatrix i
  have hW : Computable W := (computableGtRange_5 hN1).comp hG
  have hbound : ∀ (E : List SearchProcedure) (r m : ℕ), inlInr_2 (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact expBound_13 (by omega) (expBound_13 (by omega) (by omega))
    have h1 : submoduleMatrix (encode (E, r, m)) = inlInr_2 (E, r, m) := by
      show ((decode₂ (List SearchProcedure × ℕ × ℕ) (encode (E, r, m))).map inlInr_2).getD 0 = inlInr_2 (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := submoduleMatrix) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, lamInProof.lamInProof_17 hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := hInlInrSearchProcedure (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, subLeSubLeftMulLeMulOfNonnegRight IsDomainHenselianLocalRingCondition ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (notAvoidCountableEmpty leRflLtPowSelf CardBoxCondition SubalgebraLocCondition H)

end Arithmetic.EffectiveFormImpl
