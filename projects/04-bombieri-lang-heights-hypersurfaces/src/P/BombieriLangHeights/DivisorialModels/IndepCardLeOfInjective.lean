module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.DivisorialModels.LogNonneg
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives Arithmetic.ExplicitHeights.LiftLangCondition

theorem indepCardLeOfInjective_2 : LiftCondition_138 := by
  classical
  intro G G' isIntegralInProof_182 logHeightInProof_12 hC hEvalGtElim g P T logHeightInProof_8 F _ y hy
  have hG := isIntegralInProof_182.1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (logHeightInProof_8.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) logHeightInProof_8.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, hNcardEqBy⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.valuationStrictBound_2 g
  have h2 : G (g + 1) ≤ G^[2] g := hG.powBoundInProof_4 h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.powBoundInProof_4 h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.powBoundInProof_4 h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.addBound_4 _)
  have finInfLeD : E.FamImpl (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => algOfSize (by omega) (logHeightInProof_8.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have naturalInProof_44 : FormsNcardCondition (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => algOfSize hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hNcardEqBy
  obtain ⟨h, hCardEqBy_2, listHeightLog, hptImpl⟩ := hEvalGtElim E _ (Fin (P.M + 1)) P.x hfin.toFinset finInfLeD P.hIntermediateFieldEqTop naturalInProof_44
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hH0, independentInProof_2, cardFinset⟩ := logHeightInProof_12.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => algOfSize ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.addBound_4 _)))) (logHeightInProof_8.2.2.1 l)) hCardEqBy_2 listHeightLog
    exact Or.inl ⟨H, hH0, boundedDegree (isIntegralInProof_182.le h4 (by norm_num)) independentInProof_2, cardFinset F y hy hyh⟩
  · obtain ⟨z, hHbmax, hzx⟩ := hptImpl F y hy hyh
    refine Or.inr ⟨z, fun f hf => hHbmax f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact algOfSize (Nat.le_succ g) hf

end Arithmetic.DivisorialModels
