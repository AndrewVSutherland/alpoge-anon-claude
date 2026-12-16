module
public import P.SmallPlaneModels.ChartEquations.ExistsCharZeroIsAlgClosed
public import P.SmallPlaneModels.ChartEquations.InjectiveValuationSubringCondition

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, submoduleInProof_4 (k o) (K o)] {σ : DepTauCardDepData}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.mvPowerSeries_2 → B[X][Y]}

namespace DPosEtaTopIrredData

abbrev EtaCarrier (β : DPosEtaTopIrredData σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.irredInProof * β.d)

def inlInf (β : DPosEtaTopIrredData σ) : β.EtaCarrier → σ.mvPowerSeries_2
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.finiteIndexInProof_3 i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.irredInProof_4 i e] j

structure DependsOnMeasureCondition (β : DPosEtaTopIrredData σ) : Prop where
  injective : Function.Injective β.inlInf
  ne : ∀ c j l, β.inlInf l ≠ σ.s c j

theorem flatLeCard (β : DPosEtaTopIrredData σ) (hβ : β.toAffinePoint_2) (etaInProof_2 : β.DependsOnMeasureCondition) (h : σ.MapRingHomCondition ev ξ υ G N)
    (hB : EqZeroSolveMatrixMapRingHomData ev) (hN : ∀ s, CoeffCondition_5 (σ.wt s * σ.irredInProof ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : InjectiveValuationSubringCondition ev ξ π a) :
    ∃ (x : σ.EqnNumUnitIrredCases → B) (y : β.CoeffValueInverseIrredCases → B), DepTauCardDepData.Core x ∧ AnalyticOnNhdSubfieldCondition y x ∧ DepTauCardDepData.kerEqIdeal x = G ∧
      (∀ s, s ∉ Set.range β.inlInf → DepTauCardDepData.chartSize_2 x s = N s) ∧ monomialCoeff y = π ∧ valueInProof y = a ∧
      σ.MapRingHomCondition ev ξ υ (DepTauCardDepData.kerEqIdeal x) (DepTauCardDepData.chartSize_2 x) := by
  classical
  obtain ⟨u, hu, hEta⟩ := h.valuationSubringEqS hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, hLe_65, hfac, hrootsInProof_8⟩ := β.adjoinRootIdentity hβ h hB hπ hd ha
  let val : β.EtaCarrier → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have hvalImpl : ∀ l, σ.CoeffConditionSubmoduleCondition ev ξ υ G (σ.wt (β.inlInf l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [inlInf, σ.hInfIdentity j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.inlInf val N with hN'
  have hInlInfEqInjective : ∀ l, N' (β.inlInf l) = val l := fun l => etaInProof_2.injective.extend_apply _ _ l
  have hExtendApplyIdentity : ∀ s, s ∉ Set.range β.inlInf → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have hNsImpl : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    hExtendApplyIdentity _ fun ⟨l, hl⟩ => etaInProof_2.ne c j l hl
  have hByIdentity_32 : σ.MapRingHomCondition ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [hNsImpl]) fun s => ?_
    by_cases hs : s ∈ Set.range β.inlInf
    · obtain ⟨l, rfl⟩ := hs
      simp only [DepTauCardDepData.chartSize_5, hInlInfEqInjective]
      exact (hvalImpl l).2 o
    · simp only [DepTauCardDepData.chartSize_5, hExtendApplyIdentity s hs]
      exact (h o).mem s
  have hdegImpl : ∀ s, CoeffCondition_5 (σ.wt s * σ.irredInProof ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.inlInf
    · obtain ⟨l, rfl⟩ := hs
      rw [hInlInfEqInjective]
      exact (hvalImpl l).1
    · rw [hExtendApplyIdentity s hs]
      exact hN s
  have hInfEqInl : ∀ j, N' (σ.inf j) = u j := fun j => hInlInfEqInjective (.inl j)
  have hinf : σ.ChartSizeBaseCondition G N' := by
    simp only [DepTauCardDepData.ChartSizeBaseCondition, hNsImpl, hInfEqInl]
    exact hEta
  obtain ⟨x, hx, hSubalgebraEqLeTrans, hxNImpl⟩ := hByIdentity_32.coreInProof_6 hB hdegImpl hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.mulEqOne_29 fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.CoeffValueInverseIrredCases → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have aevalEqEvalEval : monomialCoeff y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have arithmeticCondition_167 : valueInProof y = a := rfl
  have hEtaEqInr : N' β.eta = η := hInlInfEqInjective (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => hInlInfEqInjective (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => hInlInfEqInjective (.inr (.inr (.inr (1, i, e))))
  have hInrIdentity_14 : ∀ i e, N' (β.irredInProof_4 i e) = E i e := fun i e => hInlInfEqInjective (.inr (.inr (.inr (2, i, e))))
  have hInrIdentity_60 : ∀ i, N' (β.finiteIndexInProof_3 i) = A i := fun i => hInlInfEqInjective (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, hSubalgebraEqLeTrans, fun s hs => ?_, aevalEqEvalEval, arithmeticCondition_167, ?_⟩
  · change β.EvalDerivationPolynomialCondition (DepTauCardDepData.kerEqIdeal x σ.chartSize) (DepTauCardDepData.chartSize_2 x) (monomialCoeff y) (valueInProof y)
    rw [hSubalgebraEqLeTrans, hxNImpl, aevalEqEvalEval, arithmeticCondition_167]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [hNsImpl, hEtaEqInr]
      exact hLe_65
    · rw [htop, hbot, hEtaEqInr]
      exact hfac i e
    · simp only [hNsImpl, hInrIdentity_60, hInrIdentity_14, htop, hbot]
      exact hrootsInProof_8 i
  · rw [hxNImpl]
    exact hExtendApplyIdentity s hs
  · rw [hSubalgebraEqLeTrans, hxNImpl]
    exact hByIdentity_32

end DPosEtaTopIrredData

end Arithmetic.CurveReduction
