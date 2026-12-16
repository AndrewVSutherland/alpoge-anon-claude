import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.BirationalData

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace cellsCell_2

theorem isUnitInProof_44 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem isUnitToSubring {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem arithmeticGenusEq_3 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [MvPolynomialPolynomialConstBallData.c, MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff]

theorem sizeBound (cells : TopIntSmulSubData) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : MvPolynomialPolynomialConstBallData K g) (hvImpl : D.IsAdmissibleImpl)
    (hn : D.SubMatrixLowRelEqCases) (prodMulDistribHprod : ∀ p ∈ rangeIccInProof g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : MvPolynomialPolynomialConstBallData O g, D₀.IsAdmissibleImpl ∧ D₀.SubMatrixLowRelEqCases ∧ D₀.map O.subtype = D := by
  have hallImpl := (cells.rootIff.generate K O.toSubring g D hg
    (isUnitToSubring O hq _ (Nat.factorial_ne_zero _)) hvImpl).2 hn prodMulDistribHprod
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.rootIff.genusInProof K g D hvImpl).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, hallImpl j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end cellsCell_2

theorem cellsCell_2 : ArithmeticGenusCondition_26 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' hform hptImpl hslImpl O ev hOverBound hgood
  obtain ⟨z, hz, hzO, l, hl⟩ := hgood
  obtain ⟨b, D, aevalElim_16, hcoImpl⟩ := (hD.formsImpl K C hform z).1 hz
  obtain ⟨⟨-, hDv, hCells_17, Φ, hΦ, -⟩, hDn, -⟩ := aevalElim_16
  have hq : ∀ c : ℚ, (c : K) ∈ O := hOverBound.2.1
  have prodMulDistribHprod : ∀ p ∈ rangeIccInProof g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := hzO q
    rw [← hcoImpl] at h
    exact h
  obtain ⟨D₀, hv0Impl, hn0Impl, hmapImpl⟩ := cellsCell_2.sizeBound cells O hq hg D hDv hDn prodMulDistribHprod
  subst hmapImpl
  refine ⟨D₀, Φ, hv0Impl, hn0Impl, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (cellsCell_2.isUnitInProof_44 O hq _ (Nat.factorial_ne_zero _)) hv0Impl hn0Impl hCells_17
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.imLmEqReLm co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.imLmEqReLm co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.imLmEqReLm co i)) =
        (D₀.map O.subtype).imLmEqReLm co := by
      funext i
      simp [MvPolynomialPolynomialConstBallData.imLmEqReLm, cellsCell_2.arithmeticGenusEq_3]
    rw [e] at h
    rw [← hcoImpl, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.imLmEqReLm co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
