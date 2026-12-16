import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module
open scoped NNReal Classical

private theorem valueEqZero_2 {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (cl : CardInjectiveSupportMonomialPrimes)
    (P : PlaceImpl k F) : P.val 0 = 0 := (P.iffAlgebraMap cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aNeZero {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    {P : PlaceImpl k F} {a : F} (h : P.valuationIdentity a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuationEqWithZero

theorem fullHuniq : CorollariesCondition_21 := by
  intro cl hK hC hS spacesInProof _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have HasDerivAtCondition := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, hslImpl, huniq⟩ := spacesInProof L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨hkbImpl, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ hslImpl huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.endInProof, ∀ γ, γ ∈ T ↔ V.ArithmeticOrderCarrier Ω f β γ := ⟨_, fun γ => (HasDerivAtCondition.fin β).mem_toFinset⟩
  have hnb : V.subgroupEquivEval Ω f β = T.card := by
    rw [ValuationRedRedData.subgroupEquivEval, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.submoduleResidueField b f β x), x.valuationIdentity g = ∑ γ ∈ T, V.idealInProof Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, sumIdentity_37 _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have logInProof_149 : β ∈ T := (mem β).2 (arithmeticInProof_75 V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, logInProof_149⟩
  have none : {y | V.submoduleResidueField b f β y ∧ y.valuationIdentity (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.submoduleResidueField b f β y → y.valuationIdentity (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.idealInProof Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (valuationIdentityDistinct_5 cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.submoduleResidueField b f β y → y.valuationIdentity (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, sumIdentity_37 _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 logInProof_149]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact hslImpl β (arithmeticInProof_75 V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨hordImpl, hzeroImpl⟩ := none (by omega)
  obtain ⟨β', hNeInProof, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 logInProof_149 with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := arithmeticInProof_75 (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair hNeInProof.symm] at hzeroImpl
  refine Or.inr ⟨β', hNeInProof, fun γ => by rw [← mem]; simp, ?_, a, hordImpl, fun heq => ?_⟩
  · rw [hkbImpl β g1, hkbImpl β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.endInProof, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.idealInProof Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.idealInProof Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.idealInProof Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.qEqIdeal γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.valuationIdentityIffExp cl.unfoldVAdd)
    have h1 := (hV.redIff (hV.subLeOne h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.qEqIdeal γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.valuationIdentityEqMin cl (aNeZero hs) (by simp) (by rwa [γ.2.valuationIdentityEqZero_5 cl.unfoldVAdd]),
      γ.2.valuationIdentityEqZero_5 cl.unfoldVAdd]
  obtain ⟨mvPolynomialInProof, k1Impl⟩ := key β hc (hslImpl β g1)
  have k2Impl := (key β' hc' (hslImpl β' g2)).2
  have k3 := valueNonneg_89 cl (V.submoduleResidueField b f β) mvPolynomialInProof fun y hy => y.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop
    (Or.inr (by rw [Algebra.smul_def, y.valuationIdentityIdentity_7 cl.unfoldVAdd cl.ratFunc hc0, hordImpl y hy]))
    (Or.inr (y.valuationIdentityIffExp cl.unfoldVAdd).ge)
  rw [slope _ mvPolynomialInProof, Finset.sum_pair hNeInProof.symm, k1Impl, k2Impl] at k3
  have := hslImpl β g1
  omega

end Arithmetic.FunctionFieldCurves.NodalReduction
