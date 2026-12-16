module
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private lemma valueNeZero_422 (hθ : MatrixSiegelCondition_11) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
    (hρ : RingHomKerCondition L i τ M F ρ) (d : CharZeroDerivationRankGermData g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ idealMvPolynomial_3 L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have hzeroImpl := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at hzeroImpl
  exact hz (congrFun hzeroImpl z)

theorem subtypeDivEqZeroIff : TopFormModelCondition := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have hvalImpl := congrArg Subtype.val h
  change ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)) = 0 at hvalImpl
  rcases div_eq_zero_iff.mp hvalImpl with hc | h0
  · exact valueNeZero_422 hθ hτ hρ c hc
  · exact valueNeZero_422 hθ hτ hρ _ h0

end Arithmetic.AbelianHeights
