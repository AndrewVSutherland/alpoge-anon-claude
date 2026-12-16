import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition DependsOnMeasureCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem leOfEq {β : Type} [Fintype β] {V : β → submoduleInProof_16} {w : β → ℝ} {I : Finset MixedAlphabetIndex}
    (h : DependsOnMeasureCondition V w I) : LocMeasureCondition V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valueEqZero_39])⟩

private theorem elimInProof_156 {α β : Type} [Fintype α] [Fintype β] {U : α → submoduleInProof_16} {V : β → submoduleInProof_16} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset MixedAlphabetIndex} (hU : LocMeasureCondition U u 0) (logDetGt : ∀ a, DependsOn (U a) (I : Set MixedAlphabetIndex)) (hV : DependsOnMeasureCondition V v I')
    (disjointSpan : Disjoint I I') : LocMeasureCondition (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, derivationDetLaw, -⟩ := Arithmetic.E.arithmeticElimInr
  simpa using derivationDetLaw U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV disjointSpan (fun _ _ _ _ => rfl) logDetGt hU
    (fun _ => le_rfl) (by simp [ArithmeticProofFramework.ResidueGeometry.eventProbability])

theorem varArithmeticDep_6 : DepConditionHeightTransferCondition_2 := by
  intro liouvilleInProof liouvilleInProof_45 liouvilleInProof_26 existsMatrixDiagonal A n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureIdentity, -⟩ := Arithmetic.E.arithmeticElimInr
  have bGt := liouvilleInProof K dep τ hstdImpl.num hshapeImpl
  obtain ⟨sinInProof, I₀, -, hadmissible⟩ := boxMeasureIdentity (∅ : Finset MixedAlphabetIndex) (K.filterInProof_4 (logHeightLeFinrank_2 K dep τ))
  obtain ⟨hDepInl, I₁, d₁, hIndepEqMono⟩ := boxMeasureIdentity I₀ fun x : DepMatrixCarrier K dep => K.filterInProof_4 (logHeightLeFinrank_2 K dep τ) (.inl x, ∅)
  obtain ⟨hHdisjDep, I₂, d₂, ratFunc_85⟩ := boxMeasureIdentity (I₀ ∪ I₁) fun x : matrixInProof_2 dep => K.filterInProof_4 (logHeightLeFinrank_2 K dep τ) (.inr x, ∅)
  have left : ∀ {V : submoduleInProof_16} {I : Finset MixedAlphabetIndex} (J : Finset MixedAlphabetIndex), DependsOn V (I : Set MixedAlphabetIndex) →
      DependsOn V ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : submoduleInProof_16} (I : Finset MixedAlphabetIndex) {J : Finset MixedAlphabetIndex}, DependsOn V (J : Set MixedAlphabetIndex) →
      DependsOn V ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hDepIdentity_8 := elimInProof_156 (elimInProof_156 (leOfEq hadmissible) hadmissible.1 hIndepEqMono d₁)
    (Sum.rec (fun l => left I₁ (hadmissible.1 l)) fun x => right I₀ (hIndepEqMono.1 x)) ratFunc_85 d₂
  let e : toLexInProof K dep × K.C → (toLexInProof K dep × K.C ⊕ DepMatrixCarrier K dep) ⊕ matrixInProof_2 dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = Sum.elim (Sum.elim sinInProof hDepInl) hHdisjDep ∘ e := ⟨_, rfl⟩
  have elimInProof_171 : LocMeasureCondition Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep τ)) 0 := by
    convert unfoldMeasure _ _ _ hDepIdentity_8 ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have zMod_16 : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set MixedAlphabetIndex) := fun x c hc => by simpa [hZImpl, e, hc] using hadmissible.1 (x, c)
  have detLaw : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set MixedAlphabetIndex) := fun x => by simpa [hZImpl, e] using hIndepEqMono.1 x
  have sumSubDistribSubEqAddNegGt : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set MixedAlphabetIndex) := fun x => by simpa [hZImpl, e] using ratFunc_85.1 x
  have hElimIdentity_7 : LocMeasureCondition (Z ∘ Prod.map Sum.inl id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep τ ∘ Sum.inl)) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hElimIdentity_9 : LocMeasureCondition (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep τ ∘ algebraMapIdentity K dep τ)) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Prod.map (algebraMapIdentity K dep τ) id, bGt.injectiveInProof_2.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleInProof_45 K hstdImpl (Z ∘ Prod.map Sum.inl id) (logHeightLeFinrank_2 K dep τ ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimIdentity_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleInProof_45 K hstdImpl Z (logHeightLeFinrank_2 K dep τ) (depInProof_5 K dep τ) elimInProof_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntIdentity_2 : ∀ α : matrixInProof_2 dep, K.CardNatAbsCondition (IntMetricSpaceMulActionDepClass.int α) ((logHeightLeFinrank_2 K dep τ ∘ algebraMapIdentity K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleInProof_45 K hstdImpl (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (logHeightLeFinrank_2 K dep τ ∘ algebraMapIdentity K dep τ)
    (polynomialMvPolynomial K dep τ ω) hElimIdentity_9 hIntIdentity_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexInProof K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDepIdentity_10 : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erImpl 60) 100 1 :=
    liouvilleInProof_26 K hstdImpl.num Sum.inl Z _ _ _ _ _ _ elimInProof_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, comapBound, hU⟩ := existsMatrixDiagonal K hstdImpl.num Z (logHeightLeFinrank_2 K dep τ) I₀ (I₁ ∪ I₂) (aevalEqCoeff K dep τ) y₀ elimInProof_171 bGt.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) zMod_16
    (Sum.rec (fun x => left I₂ (detLaw x)) fun x => right I₁ (sumSubDistribSubEqAddNegGt x)) hDepIdentity_10
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjointSpan := d₂
    dependsOnInl := fun x c => if hc : c = ∅ then hc ▸ right I₀ (detLaw x) else left I₁ (zMod_16 _ c hc)
    dependsOnInr := sumSubDistribSubEqAddNegGt
    side := ⟨Finset.subset_union_left, zMod_16, comapBound⟩
    hElimGt := elimInProof_171
    depFilter := hElimIdentity_9
    inlDep := hy₀
    depInProof_9 := hDepIdentity_10
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depInProof_16 := fun ω => liouvilleInProof_26 K hstdImpl.num (algebraMapIdentity K dep τ) Z _ _ _ _ _ _ elimInProof_171.1 bGt.injectiveInProof_2
      bGt.kind.2 (bGt.hDepIdentity ω).1 (bGt.hDepIdentity ω).2 (hΘ ω).2.1
    existsMatrixDiagonal := hU }⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
