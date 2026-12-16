import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem fullHN : ArithmeticAbelianHeightsCondition_5 := by
  intro hC extInProof_5 hCe hOrderOfEqP hNO logMax_19 depInProof_134 selfInProof_3
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.AlgebraMapSubringSelfOffDiagData b f := extInProof_5 L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := depInProof_134 L Ω F b S V hb hV f hN
  obtain ⟨hf', hDimIdentity_2, -⟩ := hOrderOfEqP L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : coeffEqSupport Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - coeffEqSupport Ω l)⁻¹ with hg
  have hHomogeneousIdentity_3 : V.AlgebraMapSubringSelfOffDiagData b g := extInProof_5 L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.logBound_5 l
  have rEqZero : f ≠ 0 := fun h => hCK.tNeAlgebraMap 0 (by simp [h])
  have hAlgebraMapNeSubNeZero : f - algebraMap Ω F u ≠ 0 := fun h => hCK.tNeAlgebraMap u (sub_eq_zero.1 h)
  have hAlgebraMapEqInvMulCancel : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ hAlgebraMapNeSubNeZero]
  have hTopIdentity_52 : ∀ β, β ∉ S.rangeBound → S.topInProof β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold FintFieldAlgRedData.rangeBound
    rw [Set.Finite.mem_toFinset]
    exact h
  have hglue : ∀ {h : F}, V.ValuationSubringTranscendentalPair b h → ∀ β, V.CoeffEvalCondition h β → V.ArithmeticOrderCarrier Ω h β (S.topInProof β) := by
    intro h hHDvdAlgebraMap β hr
    by_cases hβ : β ∈ S.rangeBound
    · exact hHDvdAlgebraMap.glue β hβ
    · rw [hTopIdentity_52 β hβ]
      exact arithmeticInProof_75 V hr
  have hr1 : ∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → b (x.val f) ≤ 1 → x.oneLeFinrank 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.oneLeFinrank 0 (f - algebraMap Ω F u) :=
      x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hx1 (x.algebraMapInProof_4 hC.ratFunc u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.algebraMapInProof_8 hC.ratFunc_2 hx1
    have hv2Impl : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hx3 hfr, hAlgebraMapEqInvMulCancel,
        ← map_one (algebraMap Ω F), x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    have hOneIdentity_14 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, hv2Impl, map_one]
    have hPowEqAlgebraMap : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPowEqAlgebraMap (by positivity)) (by rwa [mul_one])
    rw [hOneIdentity_14] at h5
    exact lt_irrefl _ h5
  have hr2Impl : ∀ x : PlaceImpl Ω F, ¬(x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1) → x.oneLeFinrank 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.oneLeFinrank 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.algebraMapInProof_8 hC.ratFunc_2 hx1
      have hValueDistinct : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.oneLeFinrank 0 (f - algebraMap Ω F u) :=
        x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hx1 (x.algebraMapInProof_4 hC.ratFunc u)
      have hordImpl : x.valuationIdentity (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h hAlgebraMapNeSubNeZero
        · by_contra hNeInProof
          have h1 : x.oneLeFinrank 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact hValueDistinct (hv1 ▸ x.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h1)
      have hgr : x.oneLeFinrank 0 g := by
        right
        rw [hg, hcst, x.orderIdentity hC.unfoldVAdd hAlgebraMapNeSubNeZero, hordImpl]
        omega
      refine ⟨hgr, ?_⟩
      have hv2Impl : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hgr hfr, hAlgebraMapEqInvMulCancel,
          ← map_one (algebraMap Ω F), x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
      have hOneIdentity_14 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, hv2Impl, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [hOneIdentity_14] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have hx1Impl := not_or.1 hx1
      have hneg : x.valuationIdentity f < 0 := by
        have h := hx1Impl.2
        omega
      have hordImpl : x.valuationIdentity (f - algebraMap Ω F u) = x.valuationIdentity f := by
        have h1 : x.oneLeFinrank (x.valuationIdentity f) (f - algebraMap Ω F u) :=
          x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (Or.inr le_rfl) (x.leTransInProof hneg.le (x.algebraMapInProof_4 hC.ratFunc u))
        rcases h1 with h | h
        · exact absurd h hAlgebraMapNeSubNeZero
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.oneLeFinrank (x.valuationIdentity f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.addValuationWithTop Ω F x _ _ _ (Or.inr (by omega)) (x.leTransInProof (by omega) (x.algebraMapInProof_4 hC.ratFunc u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact rEqZero h2
          · omega
      have hgp : 1 ≤ x.valuationIdentity g := by
        rw [hg, hcst, x.orderIdentity hC.unfoldVAdd hAlgebraMapNeSubNeZero, hordImpl]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have hvImpl : x.val g = 0 := x.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [hvImpl, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.endInProof := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.ratFunc_8 L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (PlaceImpl L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, hPlace_19⟩ : ∃ sp : PlaceImpl Ω F → S.endInProof, ∀ x, sp x = if x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.submoduleResidueField b f β x) else Classical.epsilon (fun β => V.submoduleResidueField b g β x) :=
    ⟨_, fun _ => rfl⟩
  have hcen1 := hCe L Ω F b S V hb hV f hf
  have hcen2 := hCe L Ω F b S V hb hV g hf'
  have hExpIdentity_21 : ∀ x, x.oneLeFinrank 0 f → b (x.val f) ≤ 1 → V.submoduleResidueField b f (sp x) x := by
    intro x h1 h2
    rw [hPlace_19, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (hcen1.1 x h1 h2)
  have hsp2 : ∀ x, ¬(x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1) → V.submoduleResidueField b g (sp x) x := by
    intro x h
    rw [hPlace_19, if_neg h]
    obtain ⟨h1, h2⟩ := hr2Impl x h
    exact Classical.epsilon_spec (hcen2.1 x h1 h2.le)
  have hMvPolynomialIdentity_10 : ∀ γ x, ¬(x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1) → V.submoduleResidueField b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g hHomogeneousIdentity_3.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (hr2Impl x hx).2
    exact hb.xEqY_2 h1 h2
  obtain ⟨-, -, hSelf⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, hHNInProof_3⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.CoeffEvalCondition f β → ∀ x, (sp x = β ∨ sp x = S.topInProof β) ↔ V.submoduleResidueField b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1
      · have hc := hExpIdentity_21 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.closedIffMvPolynomial _ _ x hc).2 (arithmeticInProof_67 (hglue hN β hr))
      · exfalso
        have hc := hsp2 x hx
        have hrgImpl : V.CoeffEvalCondition f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (hglue hN β hr).2.1
        exact ((hDimIdentity_2 (sp x)).2.2 ⟨hc.1, hMvPolynomialIdentity_10 _ x hx hc⟩) hrgImpl
    · intro hc
      have hx1 : x.oneLeFinrank 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.eRealLeDeg (hc.2.2 f hCK.self)
      exact (hSelf β (sp x) hr).1 ((hCK.closedIffMvPolynomial β (sp x) x hc).1 (hExpIdentity_21 x hx1 hx2))
  have hA2 : ∀ β, ¬V.CoeffEvalCondition f β → ∀ x, (sp x = β ∨ sp x = S.topInProof β) ↔ V.submoduleResidueField b g β x := by
    intro β hr x
    have hr' : V.CoeffEvalCondition g β := ((hDimIdentity_2 β).2.1 hr).1
    have logHeightLeFinrank : V.ev β g = 0 := ((hDimIdentity_2 β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := hExpIdentity_21 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (hglue hN _ hc.1).2.1
          rw [S.hTopIdentity] at h2
          exact hr h2
      · have hc := hsp2 x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hHomogeneousIdentity_3.closedIffMvPolynomial _ _ x hc).2 (arithmeticInProof_67 (hglue hN' β hr'))
    · intro hc
      have hx : ¬(x.oneLeFinrank 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g hHomogeneousIdentity_3.self
        rw [logHeightLeFinrank, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (hHNInProof_3 β (sp x) hr').1 ((hHomogeneousIdentity_3.closedIffMvPolynomial β (sp x) x hc).1 (hsp2 x hx))
  have hE1 : ∀ β, V.CoeffEvalCondition f β → (fun x => sp x = β ∨ sp x = S.topInProof β) = V.submoduleResidueField b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have hE2Impl : ∀ β, ¬V.CoeffEvalCondition f β → (fun x => sp x = β ∨ sp x = S.topInProof β) = V.submoduleResidueField b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.CoeffEvalCondition f β
    · rw [hE1 β hr]
      exact logMax_19 L Ω F b S V hb hV f β hN hr
    · rw [hE2Impl β hr]
      exact logMax_19 L Ω F b S V hb hV g β hN' ((hDimIdentity_2 β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := selfInProof_3 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [hE1 β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have hNotLeIdentity_4 : 1 < w f := not_le.1 hwf
      have hMem_25 : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu hNotLeIdentity_4)]
        exact inv_lt_one_of_one_lt₀ hNotLeIdentity_4
      obtain ⟨β, hr, logHeightLeFinrank, hloc⟩ := selfInProof_3 L Ω F b S V hb hV g w hN' hw hMem_25.le
      have hnr : ¬V.CoeffEvalCondition f β := (hDimIdentity_2 β).2.2 ⟨hr, logHeightLeFinrank hMem_25⟩
      exact ⟨β, by rw [hE2Impl β hnr]; exact hloc⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
