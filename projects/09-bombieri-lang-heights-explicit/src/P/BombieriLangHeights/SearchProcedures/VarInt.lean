import P.BombieriLangHeights.SearchProcedures.ComputableGetDGt

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting Encodable ArithmeticSearchHeightsCondition_2

namespace ArithmeticSearchHeightsCondition_4

variable {α β : Type} [Primcodable α] [Primcodable β] (D : PrimcodableComputablePureREPredData)
include D

theorem bifGtComputableGt (extInProof_5 : SearchProcedureMvPolynomialCondition) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    MvPolynomialIdealCondition_2 fun a x => φ a x = ψ a x := by
  have h2 := bifGt D hφ hψ
  refine ⟨encodeInProof_2 (sMemEval D h2 (l := fun _ => [true, false]) (Computable.const _)
      (aevalEqZero_36 D extInProof_5 (X 3 - X 1))) fun a x => ?_,
    encodeInProof_2 (sMemEval D h2 (l := fun _ => [true, false]) (Computable.const _)
      (aevalEqZero_39 D extInProof_5 (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, addIdentityEq_2, yIdentity, sub_eq_zero]
    exact encodeIff (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, addIdentityEq_2, yIdentity, sub_eq_zero]
    exact encodeIff (G := fun u v => ¬ u = v)

omit D in
theorem notNotGt {R : α → (ℕ → ℂ) → Prop} (hR : MvPolynomialIdealCondition_2 R) : MvPolynomialIdealCondition_2 fun a x => ¬ R a x :=
  ⟨hR.2, encodeInProof_2 hR.1 fun _ _ => not_not.symm⟩

theorem andNotAndOrGt {R S : α → (ℕ → ℂ) → Prop} (hR : MvPolynomialIdealCondition_2 R) (hS : MvPolynomialIdealCondition_2 S) :
    MvPolynomialIdealCondition_2 fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, encodeInProof_2 (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem andNotOrGt {R S : α → (ℕ → ℂ) → Prop} (hR : MvPolynomialIdealCondition_2 R) (hS : MvPolynomialIdealCondition_2 S) :
    MvPolynomialIdealCondition_2 fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, encodeInProof_2 (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem allAnyMem {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : MvPolynomialIdealCondition_2 R) (hl : Computable l) :
    (MvPolynomialIdealCondition_2 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ MvPolynomialIdealCondition_2 fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, encodeInProof_2 (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, encodeInProof_2 (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem subalgebraMatrixLt {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : MvPolynomialIdealCondition_2 R) (hn : Computable n) :
    (MvPolynomialIdealCondition_2 fun a x => ∀ i < n a, R (a, i) x) ∧ MvPolynomialIdealCondition_2 fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := allAnyMem D hR (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange hn)
  exact ⟨⟨encodeInProof_2 h1.1 fun _ _ => by simp, encodeInProof_2 h1.2 fun _ _ => by simp⟩,
    ⟨encodeInProof_2 h2.1 fun _ _ => by simp, encodeInProof_2 h2.2 fun _ _ => by simp⟩⟩

theorem multisetMemCoeGt {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : ComputableMultisetCondition e) (hR : ComputableEncodeBoundCondition R) :
    (ComputableEncodeBoundCondition fun a x => ∀ i, R (a, e a i) x) ∧ ComputableEncodeBoundCondition fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, hLe⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, hLe]
    simp
  refine ⟨encodeInProof_2 (D.all hR hL) fun a x => ?_, encodeInProof_2 (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end ArithmeticSearchHeightsCondition_4

theorem varInt : ArithmeticSearchHeightsCondition_4 := fun extInProof_5 IsDomainHenselianLocalRingCondition D =>
  { comp := fun hφ hf hvImpl => ArithmeticSearchHeightsCondition_4.hvComputableGt D hφ hf hvImpl
    var := fun hf => ArithmeticSearchHeightsCondition_4.varComputableGt_2 D IsDomainHenselianLocalRingCondition hf
    int := fun hf => ArithmeticSearchHeightsCondition_4.varComputableGt D IsDomainHenselianLocalRingCondition hf
    val := fun hc hφ => ArithmeticSearchHeightsCondition_4.mvPolynomialVarGt D IsDomainHenselianLocalRingCondition hc hφ
    add := fun hφ hψ => ArithmeticSearchHeightsCondition_4.addGt_99 D extInProof_5 hφ hψ
    sub := fun hφ hψ => ArithmeticSearchHeightsCondition_4.subGt_38 D extInProof_5 hφ hψ
    mul := fun hφ hψ => ArithmeticSearchHeightsCondition_4.mulLeMax_4 D extInProof_5 hφ hψ
    div := fun hφ hψ => ArithmeticSearchHeightsCondition_4.andSubEqZeroGt D extInProof_5 hφ hψ
    pow := fun hφ hn => ArithmeticSearchHeightsCondition_4.powGt_50 D IsDomainHenselianLocalRingCondition hφ hn
    ite := fun hb hφ hψ => ArithmeticSearchHeightsCondition_4.andPureGt D hb hφ hψ
    cons := fun hφ hψ => ArithmeticSearchHeightsCondition_4.evalIdentitySubalgebraMatrixGt D hφ hψ
    pick := fun hT hψ => ArithmeticSearchHeightsCondition_4.computableGetDGt D IsDomainHenselianLocalRingCondition hT hψ
    sum := fun hφ hl => ArithmeticSearchHeightsCondition_4.sumGt_36 D hφ hl
    prod := fun hφ hl => ArithmeticSearchHeightsCondition_4.prodGt_50 D hφ hl
    det := fun hn hφ => ArithmeticSearchHeightsCondition_4.matrixGt_40 D IsDomainHenselianLocalRingCondition hn hφ
    polynomialMvPolynomial_10 := fun he hφ => ArithmeticSearchHeightsCondition_4.sumGtProd D he hφ
    eq := fun hφ hψ => ArithmeticSearchHeightsCondition_4.bifGtComputableGt D extInProof_5 hφ hψ
    not := fun hR => ArithmeticSearchHeightsCondition_4.notNotGt hR
    and := fun hR hS => ArithmeticSearchHeightsCondition_4.andNotAndOrGt D hR hS
    or := fun hR hS => ArithmeticSearchHeightsCondition_4.andNotOrGt D hR hS
    computableInProof_7 := fun hR hl => ArithmeticSearchHeightsCondition_4.allAnyMem D hR hl
    below := fun hR hn => ArithmeticSearchHeightsCondition_4.subalgebraMatrixLt D hR hn
    hMap_203 := fun he hR => ArithmeticSearchHeightsCondition_4.multisetMemCoeGt D he hR }

end Arithmetic.SearchHeights
