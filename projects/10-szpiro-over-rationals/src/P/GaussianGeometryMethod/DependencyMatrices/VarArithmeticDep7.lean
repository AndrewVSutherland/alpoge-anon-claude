import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem leOfEq {β : Type} [Fintype β] {V : β → submoduleInProof_16} {w : β → ℝ} {I : Finset MixedAlphabetIndex}
    (h : DependsOnMeasureCondition V w I) : LocMeasureCondition V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valueEqZero_39])⟩

theorem varArithmeticDep_6 : DepConditionHeightTransferCondition_2 := by
  intro varArithmetic liouvilleInProof liouvilleInProof_2 A d n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, unfoldMeasure_2, -, -, -, -, -, boxMeasureIdentity, derivationDetLaw, -⟩ := varArithmetic.var
  have bGt := liouvilleInProof K dep τ hstdImpl.num hshapeImpl
  have residueEqZero := liouvilleInProof_2 K hstdImpl.num (toLexInProof K dep)
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := boxMeasureIdentity (∅ : Finset MixedAlphabetIndex) (logHeightLeFinrank_2 K dep ∘ Sum.inl)
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := boxMeasureIdentity I₁ (logHeightLeFinrank_2 K dep ∘ Sum.inr)
  have hDepIdentity_8 := derivationDetLaw hDepInl (logHeightLeFinrank_2 K dep ∘ Sum.inl) 0 0 hHdisjDep (fun _ _ => 0) (logHeightLeFinrank_2 K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1 (leOfEq hIndepEqMono)
    (fun _ => le_rfl) (by simp [eventProbability])
  have elimInProof_171 : LocMeasureCondition (Sum.elim hDepInl hHdisjDep) (logHeightLeFinrank_2 K dep) 0 := by
    convert hDepIdentity_8 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hElimIdentity_7 : LocMeasureCondition (Sum.elim hDepInl hHdisjDep ∘ Sum.inl) (logHeightLeFinrank_2 K dep ∘ Sum.inl) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Sum.inl, Sum.inl_injective⟩
  have hElimIdentity_9 : LocMeasureCondition (Sum.elim hDepInl hHdisjDep ∘ algebraMapIdentity K dep τ) (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨algebraMapIdentity K dep τ, bGt.injectiveInProof_2⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hstdImpl.gMemPow (Sum.elim hDepInl hHdisjDep ∘ Sum.inl) (logHeightLeFinrank_2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    (fun x => ⟨(bGt.size (.inl x)).1, unfoldMeasure_2 _ _ _ hElimIdentity_7 x⟩) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := hstdImpl.gMemPow (Sum.elim hDepInl hHdisjDep) (logHeightLeFinrank_2 K dep) (depInProof_5 K dep τ)
    (fun x => ⟨(bGt.size x).1, unfoldMeasure_2 _ _ _ elimInProof_171 x⟩) bGt.card.1 bGt.sum.2.1
  choose Θ hΘ using fun ω => hstdImpl.gMemPow (Sum.elim hDepInl hHdisjDep ∘ algebraMapIdentity K dep τ) (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ)
    (polynomialMvPolynomial K dep τ ω) (fun x => ⟨(bGt.size _).1, unfoldMeasure_2 _ _ _ hElimIdentity_9 x⟩) bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexInProof K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim hDepInl hHdisjDep
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjointSpan := hdisj
    dependsOnInl := fun x => hIndepEqMono.1 x
    dependsOnInr := fun x => ratFunc_85.1 x
    hElimGt := elimInProof_171
    depFilter := hElimIdentity_9
    inlDep := hy₀
    depInProof_9 := residueEqZero.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depInProof_16 := fun ω => residueEqZero.ext (algebraMapIdentity K dep τ) _ _ _ _ _ _ _ bGt.injectiveInProof_2 (bGt.hDepIdentity ω).1
      (bGt.hDepIdentity ω).2 (hΘ ω).2.1 }⟩

end Arithmetic.E.RuleSystemTransfer
