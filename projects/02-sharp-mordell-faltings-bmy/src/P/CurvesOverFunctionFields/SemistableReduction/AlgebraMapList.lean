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

theorem algebraMapList : ValuationConditionCondition_37 := by
  intro cl hI hP hL hR hK hE hIn artinLSeries_19 hPl haveILimUnder L Ω F _ _ _ _ _ b hb _ X B ⟨π₀, h₀⟩ hasDerivAtEqEta
  obtain ⟨p, hp⟩ := hE L Ω b hb B
  have hx : ∀ c, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have list : ∀ z : F, (∀ c, z ≠ algebraMap Ω F c) →
      ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ GroundBasisCondition b v z := fun z hz =>
    hL L Ω F b hb z (transcendentalInProof_4 hz) (cl.sumMax Ω F z hz).1
  obtain ⟨n₀, v₀, -, hv₀⟩ := list (metricStrictBound X.x π₀.1 π₀.2) fun c h => by
    have hr : algebraMap Ω F (π₀.2 - π₀.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 h₀).2.2.symm
    rw [metricStrictBound, div_eq_iff hr, sub_eq_iff_eq_add, ← map_mul, ← map_add] at h
    exact hx _ h
  have g₀ := (hIn L Ω F b hb X.x B p _ hp π₀ h₀ ((hv₀ _).2 ⟨0, rfl⟩)).2
  obtain ⟨n, v, inj, hvImpl⟩ := list _ ((hI L Ω F b hb _ _).2 g₀).2.2.1
  choose π hπ hg using fun i => artinLSeries_19 L Ω F b hb X.x B p (v i) hp hx ((hvImpl _).2 ⟨i, rfl⟩)
  obtain ⟨S, V, e, hV, he⟩ := hR L Ω F b hb _ v (fun i => metricStrictBound X.x (π i).1 (π i).2) inj hg
  have full : GroundBasisCondition b V.v (∑ π ∈ B.offDiag, algebraMapInProof_19 X.x p π) := fun w => (hvImpl w).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [(he _).1, e.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ => ⟨e i, (he i).1 ▸ hi⟩⟩
  have int : ∀ i, ∀ ρ ∈ B.offDiag, V.v i (algebraMapInProof_19 X.x p ρ) ≤ 1 := fun i =>
    (he i).1 ▸ (hIn L Ω F b hb X.x B p _ hp _ (hπ _) (hg (e i))).1
  refine ⟨S, V, _, hV, ⟨full, hasDerivAtEqEta, fun i => ⟨_, hπ _, (he i).2⟩, ⟨p, hp, fun ρ hρ => ⟨fun y hy =>
    (hPl L Ω F b hb X.x B p y hp hx).1 hy ρ hρ, fun i => int i ρ hρ⟩⟩, fun y => (hPl L Ω F b hb X.x B p y hp hx).2,
    fun β hβ => ?_⟩, fun w => (full w).symm.trans ⟨artinLSeries_19 L Ω F b hb X.x B p w hp hx, fun ⟨ρ, hρ, h⟩ =>
      (hIn L Ω F b hb X.x B p w hp ρ hρ h).2⟩⟩
  rw [ValuationRedRedData.CoeffEvalCondition, (hV.polynomialIdentityEqIsLocalRing _ _ (int β.1)).1]
  exact β.2.sumMembership cl.addValuationWithTop _ _ _ (haveILimUnder L Ω F b S V hb hV X.x B p β hp _ (hπ _) (he _).2 hβ)

end Arithmetic.FunctionFieldCurves.NodalReduction
