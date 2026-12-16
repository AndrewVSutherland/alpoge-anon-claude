import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

open GenusImpl.MetricBallCondition
open GenusImpl.MetricBallCondition Set Cone GenusImpl
open scoped LaurentSeries

namespace cellHform_3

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

theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : CellData R g n)
    (ρ : R →+* R') (p : CardCarrier n) : (D.map ρ).evalIdentity_2 p = ρ (D.evalIdentity_2 p) := by
  rcases p with p | p
  · exact arithmeticGenusEq_3 D.toMvPolynomialPolynomialConstBallData ρ p.1 p.2
  · rfl

theorem valueEqAlgebraMap {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    valueImpl (ρ ∘ p) (y.map ρ) = ρ (valueImpl p y) := by
  unfold valueImpl
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem sizeBound (cells : GenusImpl.NormalForms.TopIntSmulSubData) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : MvPolynomialPolynomialConstBallData K g) (hvImpl : D.IsAdmissibleImpl) (hn : D.SubMatrixLowRelEqCases)
    (prodMulDistribHprod : ∀ p ∈ GenusImpl.rangeIccInProof g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : MvPolynomialPolynomialConstBallData O g, D₀.IsAdmissibleImpl ∧ D₀.SubMatrixLowRelEqCases ∧ D₀.map O.subtype = D := by
  have hallImpl := (cells.rootIff.generate K O.toSubring g D hg
    (isUnitToSubring O hq _ (Nat.factorial_ne_zero _)) hvImpl).2 hn prodMulDistribHprod
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.rootIff.genusInProof K g D hvImpl).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, hallImpl j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end cellHform_3

theorem cellHform_3 : ArithmeticGeneratorsCondition_20 := by
  intro aevalEqZero_7 g n S₀ Q co cell hg hD K _ _ r M M' hform hptImpl hslImpl O ev hOverBound hgood
  obtain ⟨z, hz, hzO, l, hl⟩ := hgood
  obtain ⟨b, D, aevalElim_16, hcoImpl⟩ := (hD.formsImpl K M hform z).1 hz
  obtain ⟨⟨⟨-, -, hCells_17, -⟩, hDn, -⟩, hDv, Φ, hΦ, -⟩ := aevalElim_16
  have hq : ∀ c : ℚ, (c : K) ∈ O := hOverBound.2.1
  have hNormLeX : ∀ p ∈ rangeIccInProof g n, D.evalIdentity_2 p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := hzO q
    rw [← hcoImpl] at h
    exact h
  have prodMulDistribHprod : ∀ p ∈ GenusImpl.rangeIccInProof g, D.c p.1 p.2 ∈ O := fun p hp =>
    hNormLeX (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, hv0Impl, hn0Impl, hmapImpl⟩ :=
    cellHform_3.sizeBound aevalEqZero_7.cells O hq hg D.toMvPolynomialPolynomialConstBallData hDv.1 hDn prodMulDistribHprod
  have hallImpl : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← hmapImpl, cellHform_3.arithmeticGenusEq_3]
    exact (D₀.c j w).2
  have hvalImpl : ∀ i j, D.val i j ∈ O := by
    intro i j
    have hplImpl := aevalEqZero_7.freeRingFilterCondition K g D.toMvPolynomialPolynomialConstBallData hDv.1
    refine (hplImpl.2 (D.val i) (hDv.2 i)).2.2.2.1 O.toSubring hallImpl ?_ j
    intro j' hj'
    exact hNormLeX (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨ElimCardValuationSubringCondition, hCells_20⟩ := D
  simp only at hmapImpl hvalImpl hCells_17 hDn hDv hcoImpl hΦ hNormLeX
  subst hmapImpl
  let D₁ : CellData O g n := ⟨D₀, fun i j => ⟨hCells_20 i j, hvalImpl i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, hCells_20⟩ := rfl
  have hWiIdentity : ∀ i, IsPointInProof D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, hMatrixBound, hmul⟩ := hDv.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (hMatrixBound j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := cellHform_3.valueEqAlgebraMap O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.IsAdmissibleImpl := ⟨hv0Impl, hWiIdentity⟩
  refine ⟨D₁, Φ, hv1, hn0Impl, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (cellHform_3.isUnitInProof_44 O hq _ (Nat.factorial_ne_zero _)) hv1 hn0Impl hCells_17
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.evalIdentity_2 ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.evalIdentity_2 ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.evalIdentity_2 ∘ co) i)) =
        (D₁.map O.subtype).evalIdentity_2 ∘ co := by
      funext i
      simp [cellHform_3.evalIdentityIdentity_4]
    rw [e, hD1, hcoImpl] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.evalIdentity_2 ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
