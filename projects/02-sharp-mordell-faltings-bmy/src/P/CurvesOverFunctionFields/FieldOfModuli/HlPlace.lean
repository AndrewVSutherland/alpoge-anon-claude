import P.CurvesOverFunctionFields.FieldOfModuli.InlValuationIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.FinsumMemInterSupportEqMemIcoTheory

open Arithmetic.FunctionFieldCurves

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F']
  [Algebra k' F']

omit [IrreducibleSubmoduleCondition k F] in
theorem iffUnfoldPlace (j : F →+* F') (P : PlaceImpl k F) (P' : PlaceImpl k' F')
    (hP : ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) (n : ℤ) (f : F) : P'.oneLeFinrank n (j f) ↔ P.oneLeFinrank n f := by
  unfold PlaceImpl.oneLeFinrank
  rw [hP, map_eq_zero_iff j j.injective]

theorem valuationIdentityHlEq [IrreducibleSubmoduleCondition k' F'] (hL : CardInjectiveSupportMonomialPrimes) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : PlaceImpl k F) (P' : PlaceImpl k' F')
    (hP : ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) {z : F} (hz : P.valuationIdentity z = 1) (f : F) (l : ℤ) :
    P'.aevalEqZero_4 (j z) l (j f) = i (P.aevalEqZero_4 z l f) := by
  by_cases hl : l < P.valuationIdentity f
  · have hl' : l < P'.valuationIdentity (j f) := by rwa [hP]
    simp [PlaceImpl.aevalEqZero_4, hl, hl']
  have hz' : P'.valuationIdentity (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (fEqIco P hz f ((l - P.valuationIdentity f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (iffUnfoldPlace j P P' hP 0 _).mpr (valuationIdentityInl hL P hz f ((l - P.valuationIdentity f).toNat + 1))
  exact (hL.ratFunc_21 k' F' P' (j z) (j f) _ (P.valuationIdentity f) _ (fun l => i (P.aevalEqZero_4 z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem hlPlace_2 (hL : CardInjectiveSupportMonomialPrimes) (hA : IsAlgClosedGenusCondition) (hB : IsAlgClosedFrameCondition) : IsAlgClosedDerivationCondition_2 := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨hInjBound, -, -, -, hplImpl, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : PlaceImpl k' F', (∀ f, P'.oneLeFinrank 0 (j f)) → ∀ z, P'.valuationIdentity z = 1 → P'.oneLeFinrank 0 (a' z) := by
    intro P' hP' z hz
    refine inlValuationIdentity hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.placeCondition_2 k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.placeCondition_2 k' F' P' _).mpr (hP' g)
      · exact P'.hAlgebraMapMemR
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases hplImpl P' with ⟨P, hP⟩ | hg
    · have hz := P.evalIdentity_6 hL.ratFunc_3
      have hz' : P'.valuationIdentity (j P.aevalIff_4) = 1 := by rw [hP, hz]
      have h1 : P'.oneLeFinrank 0 (a' (j P.aevalIff_4)) := by
        rw [hc]
        exact (iffUnfoldPlace j P P' hP 0 _).mpr (hF P)
      exact comapBound hL P' d' a' hl' hz' (P'.evalIdentity_6 hL.ratFunc_3) h1
    · exact hgen P' hg _ (P'.evalIdentity_6 hL.ratFunc_3)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.valuationIdentity (j P.aevalIff_4) = 1 := by rw [hP', P.evalIdentity_6 hL.ratFunc_3]
    have h1 := comapBound hL P' d' a' hl' (P'.evalIdentity_6 hL.ratFunc_3) hz' (hF' P')
    rw [hc] at h1
    exact (iffUnfoldPlace j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', hD'', hR''⟩ := hB k F k' F' i j hE X
  have ecInProof_2 : X' = X'' := by
    have hD := hL.derivationCondition k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst ecInProof_2
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : PlaceImpl k F → PlaceImpl k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).valuationIdentity (j f) = P.valuationIdentity f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.valuationIdentity f = Q.valuationIdentity f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply PlaceImpl.pEqQ
    ext f
    rw [hL.placeCondition_2 k F P f, hL.placeCondition_2 k F Q f]
    unfold PlaceImpl.oneLeFinrank
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : PlaceImpl k' F' => X'.finrankBound P' (j q * a' P'.aevalIff_4 / X'.D P'.aevalIff_4)),
      P' ∈ Set.range φ := by
    intro P' hNeInProof
    rcases hplImpl P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (finrankBoundEqZero hL X' a' hq' P' (P'.evalIdentity_6 hL.ratFunc_3)
        (hgen P' hg _ (P'.evalIdentity_6 hL.ratFunc_3))) hNeInProof
  have htermImpl : ∀ P : PlaceImpl k F, X'.finrankBound (φ P) (j q * a' (φ P).aevalIff_4 / X'.D (φ P).aevalIff_4) =
      i (X.finrankBound P (q * a P.aevalIff_4 / X.D P.aevalIff_4)) := by
    intro P
    have hz := P.evalIdentity_6 hL.ratFunc_3
    have hw : (φ P).valuationIdentity (j P.aevalIff_4) = 1 := by rw [hφ, hz]
    have hz' := (φ P).evalIdentity_6 hL.ratFunc_3
    rw [finrankBoundIdentity_33 hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.finrankBound
    rw [hL.ratFunc_43 k' F' X' (φ P) _ _ _ hz' hw, hc, hD'', ← map_mul, ← map_div₀, ← map_div₀]
    exact valuationIdentityHlEq hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold flipCondition
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr htermImpl]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end Arithmetic.FunctionFieldCurves.FieldOfModuli.FinsumMemInterSupportEqMemIcoTheory

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

theorem hlPlace : ArithmeticSubringConditionCondition_14 := fun hL hA hB => FinsumMemInterSupportEqMemIcoTheory.hlPlace_2 hL hA hB

end Arithmetic.FunctionFieldCurves.FieldOfModuli
