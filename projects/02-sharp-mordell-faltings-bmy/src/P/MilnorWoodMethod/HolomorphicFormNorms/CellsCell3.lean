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

namespace cellsCell

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem hIdentity (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem arithmeticGenusEq_3 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [MvPolynomialPolynomialConstBallData.c, MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff]

theorem cEqD_2 {C D : MvPolynomialPolynomialConstBallData R g} (hg : C.cardLeDistBound = D.cardLeDistBound) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
  cases C
  cases D
  simp only [MvPolynomialPolynomialConstBallData.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [MvPolynomialPolynomialConstBallData.c] using this

theorem cIdentity_5 {C D D' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} (h : C.OrderTacticData μ D) (h' : C.OrderTacticData μ D') :
    D = D' :=
  cEqD_2 (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem injectiveTensorProduct {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem hahnSeriesMapCoeff {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : MvPolynomialPolynomialConstBallData R g)
    (h : (D.map ρ).SubMatrixLowRelEqCases) : D.SubMatrixLowRelEqCases := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨injectiveTensorProduct hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [MvPolynomialPolynomialConstBallData.top] using this)

theorem subsemiringDepC (extInProof_5 : CoeffConditionAlgEquivCondition) {C D E : MvPolynomialPolynomialConstBallData R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.subsemiringDep D μ Φ) (h2 : D.subsemiringDep E ν Ψ) : C.subsemiringDep E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((extInProof_5 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end cellsCell

theorem cellsCell : ArithmeticGenusCondition_30 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' hform _ hslImpl O ev μ hplImpl hinImpl hgeImpl
  obtain ⟨isDiscreteValuationRingComap_4, logHeightLeNum, hsurj, hkerImpl⟩ := hplImpl
  have := isDiscreteValuationRingComap_4
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have finsuppSingle_53 : IsUnit (small g : O) := by
    have hNeInProof : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using logHeightLeNum ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [hNeInProof])⟩
  obtain ⟨a, D, hDv, hscImpl, hnb⟩ := cells.powMemO O K (Fin r) g C C' μ hg finsuppSingle_53 hform.1 hslImpl
    (by
      obtain ⟨a, ha⟩ := hinImpl
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, hvImpl⟩ := hgeImpl a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd hvImpl (not_le.mpr hy))
  obtain ⟨b, hUnivIdentity_2⟩ := hslImpl.1 a
  obtain ⟨⟨-, hcoverAdm, -, Φ₁, hΦ₁, -⟩, shortInProof_3, -⟩ := id hUnivIdentity_2
  obtain ⟨C'', Φ₂, -, hPowEqMulLeOne, hiso2, -, -, hn2, -⟩ :=
    (cells.rootIff.genusInProof K g (C' a) hcoverAdm).2.2.2.2.1 μ
  have hD'' : D.map (algebraMap O K) = C'' := cellsCell.cIdentity_5 hscImpl hPowEqMulLeOne
  have hDn : D.SubMatrixLowRelEqCases := cellsCell.hahnSeriesMapCoeff hinj D (hD'' ▸ hn2 shortInProof_3)
  refine ⟨D, Φ₁.trans Φ₂, hDv, hDn, ?_, ?_, ?_⟩
  · rw [← hsub, hD'']
    simpa using cellsCell.subsemiringDepC cells.rootIff.genusInProof_2 hΦ₁ hiso2
  ·
    intro hUnivGtGood
    have hkerImpl_2 : maximalIdeal O = RingHom.ker ev := hkerImpl.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq hkerImpl_2).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq hkerImpl_2) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have hvImpl : (D.map ev).IsAdmissibleImpl := ((cells.rootIff.genusInProof O g D hDv).2.2.2.2.2.1 ℂ ev).1
    have := (cells.constantInProof ℂ g (D.map ev) hg hvImpl).2.2.2 (ResidueField O) ψ.symm hUnivGtGood
    rw [cellsCell.hIdentity, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have hcoefImpl : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := hscImpl.2 j w
      rw [cellsCell.arithmeticGenusEq_3, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).cardLeDistBound ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨hcoverAdm.card, hcoverAdm.range⟩
    obtain ⟨S, hS⟩ := hcell
    have hOrderDistinct : D.cardLeDistBound = cell S := by
      rw [hS]; exact hscImpl.1
    have hdisc := hD.discr O D S finsuppSingle_53 hDv hDn hOrderDistinct
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).imLmEqReLm co),
      (hD.formsImpl K C hform _).2 ⟨b, C' a, by rw [hS]; exact hUnivIdentity_2, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, hcoefImpl]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.imLmEqReLm co) (Q.δ S l)) := by
        by_contra hnuImpl
        apply hl
        rw [← RingHom.mem_ker, hkerImpl]
        exact (IsLocalRing.mem_maximalIdeal _).2 hnuImpl
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).imLmEqReLm co).2 = fun i => O.subtype (D.imLmEqReLm co i) := by
        funext p
        simp [MvPolynomialPolynomialConstBallData.imLmEqReLm, hcoefImpl]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
