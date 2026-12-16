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

private theorem filterBound_6 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.realInProof_2 ≤ z α) (l : σ × K.C) : K.realInProof_2 ≤ K.filterInProof_4 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardInProof_18 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem varArithmeticDep_6 : DepConditionHeightTransferCondition_2 := by
  intro liouvilleInProof liouvilleInProof_45 liouvilleInProof_26 existsMatrixDiagonal A n ι _ _ K dep τ hstdImpl hshapeImpl
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureIdentity, derivationDetLaw, -⟩ := Arithmetic.E.arithmeticElimInr
  have bGt := liouvilleInProof K dep τ hstdImpl.num hshapeImpl
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := boxMeasureIdentity (∅ : Finset MixedAlphabetIndex) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl))
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := boxMeasureIdentity I₁ (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inr))
  have hDepIdentity_8 := derivationDetLaw hDepInl (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl)) 0 0 hHdisjDep (fun _ _ => 0)
    (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1
    (leOfEq hIndepEqMono) (fun _ => le_rfl) (by simp [ArithmeticProofFramework.ResidueGeometry.eventProbability])
  set Z : toLexInProof K dep × K.C → submoduleInProof_16 := Sum.elim hDepInl hHdisjDep ∘ Equiv.sumProdDistrib _ _ _ with hZImpl
  have elimInProof_171 : LocMeasureCondition Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep)) 0 := by
    have := unfoldMeasure _ _ _ hDepIdentity_8 (Equiv.sumProdDistrib (DepMatrixCarrier K dep) (matrixInProof_2 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hZImpl]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hElimIdentity_7 : LocMeasureCondition (Z ∘ Prod.map Sum.inl id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inl)) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hElimIdentity_9 : LocMeasureCondition (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ)) 0 :=
    unfoldMeasure _ _ _ elimInProof_171 ⟨Prod.map (algebraMapIdentity K dep τ) id, bGt.injectiveInProof_2.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleInProof_45 K hstdImpl (Z ∘ Prod.map Sum.inl id) (logHeightLeFinrank_2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimIdentity_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleInProof_45 K hstdImpl Z (logHeightLeFinrank_2 K dep) (depInProof_5 K dep τ) elimInProof_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntIdentity_2 : ∀ α : matrixInProof_2 dep, K.CardNatAbsCondition (IntMetricSpaceMulActionDepClass.int α) ((logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleInProof_45 K hstdImpl (Z ∘ Prod.map (algebraMapIdentity K dep τ) id) (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ)
    (polynomialMvPolynomial K dep τ ω) hElimIdentity_9 hIntIdentity_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexInProof K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDepIdentity_10 : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erImpl 60) 100 1 :=
    liouvilleInProof_26 K hstdImpl.num Sum.inl Z _ _ _ _ _ _ elimInProof_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (toLexInProof K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ bGt.card.1
  obtain ⟨U, h, hU⟩ := existsMatrixDiagonal K hstdImpl.num Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep)) (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ) y₀ elimInProof_171
    (filterBound_6 hstdImpl.num fun x => (bGt.size x).2) hcard hDepIdentity_10
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjointSpan := hdisj
    dependsOnInl := fun x c => hIndepEqMono.1 (x, c)
    dependsOnInr := fun x c => ratFunc_85.1 (x, c)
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
