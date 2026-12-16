import P.BombieriLangHeights.SearchProcedures.IsCMCondition

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm

namespace IntegralCondition_3

lemma aevalIdentity_554 (hC : SearchProcedureMvPolynomialCondition) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : SearchProcedure, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (comapEqValuation (List.range N) η), hr, aeval_rename,
    show comapEqValuation (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [rangeIdentity_15, i.2]]

lemma valueEqZero_943 (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, SearchProcedure.val]

lemma vMemLinearMap (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, SearchProcedure.val]

lemma sound (carrierInProof_16 : PrimcodableComputableVarREPredData) (hB : MvPolynomialBoundedDegreeCondition) (logSc : NodupFilterConditionCondition) {σ : List ℕ × SpacePtsConditionCondition → ℕ}
    (hσ : ∀ G : ℕ → ℕ, PairAlgebraicIndependentCondition_6 G → ∀ N T c η x s, (∀ i ∈ T, i < N) → FilterCondition T η →
      SpacePtsConditionCondition.IsAdmissibleImpl c N T η → BelowInProof N η x → σ (T, c) ≤ s →
        SubringMulVecCondition (G s + s) T x ∨ SubmoduleCondition (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List SearchProcedure} {T : List ℕ} {Q : List SearchProcedure} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : SearchProcedureCarrier}
    (hw : IsCMCondition_2 σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : PairAlgebraicIndependentCondition_6 G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : ArithmeticSearchHeightsCondition E x) (hr : LamCountableCondition N T Q x) : SubringMulVecCondition (G s + s) T x ∨ SubmoduleCondition (fun d => d * G (s + d)) N x := by
  dsimp only [IsCMCondition_2] at hw
  obtain ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (comapEqValuation T x) = 0 := by
      by_contra hNeInProof
      exact hValuationEqMax x ⟨⟨hx, hr, hz⟩, hNeInProof⟩
    exact boundedRenameRange carrierInProof_16 hB (s := G s + s) w.2.2 (w2Impl.trans (Nat.le_add_left _ _)) submoduleExpSym hD
  · obtain ⟨η, fromBlocksApply_5, hMulEqMulNonneg_4, hPowBound_101⟩ := logSc N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.IsAdmissibleImpl N T η := by
      by_contra hno
      refine submoduleInProof_20 η ⟨hMulEqMulNonneg_4, fun L hL => ?_, fun c hc hvImpl => hno ⟨c, hc, hvImpl⟩⟩ fromBlocksApply_5
      by_contra hallImpl
      exact hz ⟨L, hL, fun U hU => by_contra fun hNeInProof => hallImpl ⟨U, hU, fun h0 => hNeInProof (valueEqZero_618 hPowBound_101 U h0)⟩⟩
    obtain ⟨c, hc, hvImpl⟩ := hc
    exact hσ G hG N T c η x s hT fromBlocksApply_5 hvImpl hPowBound_101 (w1Impl c hc)

lemma isAdicCompleteIdeal_3 (hC : SearchProcedureMvPolynomialCondition) (hD : PrimcodableComputablePureREPredData) (hT : PrimcodableComputableVarREPredData_2) (hclImpl : AvoidsCenters) (hV : IsAdmissibleSearchProcedureCondition)
    (hzInProof : FilterConditionIsAdmissibleCondition) (hAnalyticAtLeMax : ModelIsAdmissibleCondition) (σ : List ℕ × SpacePtsConditionCondition → ℕ) {N : ℕ} {E : List SearchProcedure} {T : List ℕ}
    {Q : List SearchProcedure} (hT' : ∀ i ∈ T, i < N) (hNeInProof : T ≠ []) (hgen : ∀ x, ArithmeticSearchHeightsCondition E x → CharZeroIntermediateFieldCondition (intermediateFieldRatFunc N x)) :
    ∃ w : SearchProcedureCarrier, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → IsCMCondition_2 σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, hZImpl⟩, hiso⟩ := hAnalyticAtLeMax N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, ArithmeticSearchHeightsCondition E x ∧ FilterCondition T x ∧ LamCountableCondition N T Q x ∧ BelowInProof N x ρ ∧ BelowInProof N ρ x
  obtain ⟨matrixInProof_72, -, injectiveAlgebraMap_25⟩ := existsNilCons_4 Z.toList (fun ζ ρ =>
      (∃ η, FilterCondition T η ∧ LamCountableCondition N T Q η ∧ BelowInProof N η ζ ∧ BelowInProof N ζ η) →
        FilterCondition T ρ ∧ LamCountableCondition N T Q ρ ∧ BelowInProof N ρ ζ ∧ BelowInProof N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, FilterCondition T η ∧ LamCountableCondition N T Q η ∧ BelowInProof N η ζ ∧ BelowInProof N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have hAevalIdentity_7 : ∀ η, FilterCondition T η → LamCountableCondition N T Q η →
      ∃ ρ ∈ matrixInProof_72, FilterCondition T ρ ∧ LamCountableCondition N T Q ρ ∧ BelowInProof N ρ η ∧ BelowInProof N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := hZImpl η hg hr
    obtain ⟨ρ, hρ, hp⟩ := injectiveAlgebraMap_25 ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', belowInProof_14 h3 h2, belowInProof_14 h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := existsNilCons_4 matrixInProof_72 (fun ρ (c : SpacePtsConditionCondition) => good ρ →
      ∃ x, ArithmeticSearchHeightsCondition E x ∧ FilterCondition T x ∧ LamCountableCondition N T Q x ∧ BelowInProof N x ρ ∧ BelowInProof N ρ x ∧ c.IsAdmissibleImpl N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := hzInProof N T Q x hNeInProof hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', LamCountableCondition N T Q ρ → ¬ good ρ → good ρ' → ∃ U : SearchProcedure, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ BelowInProof N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (belowInProof_14 h h2)
      exact hb ⟨x', hx', hg', hr', belowInProof_19 τ hτ, belowInProof_14 h h2⟩
    obtain ⟨f, rEqZero, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := aevalIdentity_554 hC f
    exact ⟨U, (hU ρ).trans rEqZero, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨SubmoduleMemPtsCondition, hPowEqBy_310, hPowEqPowNonneg_10⟩ := existsNilCons_4 matrixInProof_72 (fun ρ (L : List SearchProcedure) =>
      ((LamCountableCondition N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ matrixInProof_72, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : LamCountableCondition N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, hL1Impl, hL2⟩ := existsNilCons_4 matrixInProof_72 (fun ρ' (U : SearchProcedure) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, extInProof, hU2Impl⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, extInProof, fun _ => hU2Impl⟩
        · exact ⟨[], valueEqZero_943 N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' hLamBound_4 hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := hL1Impl U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' hLamBound_4
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [vMemLinearMap]
      exact one_ne_zero
  obtain ⟨SubringUnivCondition, -, algebraMapInProof_166⟩ := computableIffGt hD hT hV
  have hB' : ∀ x, IntegralConditionCondition_5 N E T Q SubmoduleMemPtsCondition x ↔ ArithmeticSearchHeightsCondition (SubringUnivCondition ((((N, E), T, Q), 0), ([], SubmoduleMemPtsCondition, []))) x := fun x => algebraMapInProof_166 ((((N, E), T, Q), 0), ([], SubmoduleMemPtsCondition, [])) x
  obtain ⟨D, hD0, hDz⟩ := hclImpl (SubringUnivCondition ((((N, E), T, Q), 0), ([], SubmoduleMemPtsCondition, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, hLz⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := hAevalIdentity_7 x hg hxr
    obtain ⟨ackBound_4, -, -, hL2⟩ := hPowEqBy_310 L hL
    obtain ⟨U, hU, hNeInProof⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact hNeInProof (valueEqZero_618 h2 U (hLz U hU))
  refine ⟨(cs, SubmoduleMemPtsCondition, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := hAevalIdentity_7 η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, hvImpl⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (belowInProof_14 hx1 h1)
      exact hc c hc' (isAdmissibleInProof_11 hD hV c hT' τ hτ hvImpl)
    · obtain ⟨L, hL, hL1Impl, -⟩ := hPowEqPowNonneg_10 ρ hρ
      obtain ⟨U, hU', hNeInProof⟩ := hU L hL
      exact hNeInProof (valueEqZero_618 h1 U (hL1Impl ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, hNeInProof⟩
    exact hNeInProof (hDz x ((hB' x).1 hx))

end IntegralCondition_3

open IntegralCondition_3 in
theorem integralCondition_4 : IntegralCondition_3 := by
  intro hC hB carrierInProof_16 hE hD hT hclImpl rEPred_3 hV hadmissible hzInProof logSc hAnalyticAtLeMax
  obtain ⟨σ, cardInProof_127, hσ⟩ := hadmissible
  refine ⟨fun z => ∃ w : SearchProcedureCarrier, IsCMCondition_2 σ (z, w), rEPredGtIsCMCondition hC carrierInProof_16 hD hT hE rEPred_3 hV cardInProof_127, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound carrierInProof_16 hB logSc hσ hT' hw G hG hnd x hx hr
  · intro hNeInProof hgen
    obtain ⟨w, hw⟩ := isAdicCompleteIdeal_3 hC hD hT hclImpl hV hzInProof hAnalyticAtLeMax σ hT' hNeInProof hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end Arithmetic.SearchHeights
