import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

open GenusImpl.MetricBallCondition
open GenusImpl.MetricBallCondition Set Cone GenusImpl
open scoped LaurentSeries

namespace cellHform_4

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem arithmeticGenusEq_2 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem hIdentity (D : CellData R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := arithmeticGenusEq_2 D.toMvPolynomialPolynomialConstBallData ρ σ
  simp only [CellData.map, h]
  rfl

theorem arithmeticGenusEq_3 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [MvPolynomialPolynomialConstBallData.c, MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff]

theorem evalIdentityIdentity_4 (D : CellData R g n) (ρ : R →+* R') (p : CardCarrier n) :
    (D.map ρ).evalIdentity_2 p = ρ (D.evalIdentity_2 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact arithmeticGenusEq_3 D.toMvPolynomialPolynomialConstBallData ρ j w
  · rfl

theorem cEqD_2 {C D : MvPolynomialPolynomialConstBallData R g} (hg : C.cardLeDistBound = D.cardLeDistBound) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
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

theorem injectiveTensorProduct {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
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

theorem subsemiringDepC (extInProof_5 : GenusImpl.CoeffConditionAlgEquivCondition) {C D E : MvPolynomialPolynomialConstBallData R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.subsemiringDep D μ Φ) (h2 : D.subsemiringDep E ν Ψ) : C.subsemiringDep E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((extInProof_5 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem powEqObj (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem valueIdentity_12 (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : valueImpl q (Φ y) = valueImpl p y := by
  unfold valueImpl
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem isAdmissibleInProof_2 (hPL : MetricDistPData) (hAlgebraMapIdentity_8 : GenusImpl.IsAdmissibleCoeffCondition) (D : CellData R g n) (hvImpl : D.IsAdmissibleImpl)
    (ρ : R →+* R') : (D.map ρ).IsAdmissibleImpl :=
  ⟨((hAlgebraMapIdentity_8 R g D.toMvPolynomialPolynomialConstBallData hvImpl.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.toMvPolynomialPolynomialConstBallData hvImpl.1).2 (D.val i) (hvImpl.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem notInPrime_2 (hPL : MetricDistPData) (hAlgebraMapIdentity_8 : GenusImpl.IsAdmissibleCoeffCondition) (D : CellData R g n) (hvImpl : D.IsAdmissibleImpl)
    (ρ : R →+* R') (h : D.notInPrime) : (D.map ρ).notInPrime := by
  obtain ⟨T, hT, hTj⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← powEqObj]
    exact ((hAlgebraMapIdentity_8 R g D.toMvPolynomialPolynomialConstBallData hvImpl.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (hTj j hj).1
  · rw [← powEqObj]
    have := (((hPL R g D.toMvPolynomialPolynomialConstBallData hvImpl.1).2 (D.val i) (hvImpl.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show valueImpl (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (hTj j hj).2 i, map_zero]

end cellHform_4

theorem cellHform_4 : ArithmeticGeneratorsCondition_16 := by
  intro aevalEqZero_7 g n S₀ Q co cell hg hD K _ _ r M M' hform _ hslImpl O ev μ hplImpl hinImpl hgeImpl
  obtain ⟨isDiscreteValuationRingComap_4, logHeightLeNum, hsurj, hkerImpl⟩ := hplImpl
  have := isDiscreteValuationRingComap_4
  have hPL := aevalEqZero_7.freeRingFilterCondition
  have hAlgebraMapIdentity_8 := aevalEqZero_7.cells.rootIff.genusInProof
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have finsuppSingle_53 : IsUnit (small g : O) := by
    have hNeInProof : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using logHeightLeNum ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [hNeInProof])⟩
  obtain ⟨a, D, hDv, hscImpl, hnb⟩ := aevalEqZero_7.tableInProof_2.2 O K (Fin r) g n M M' μ hg finsuppSingle_53 hform.2 hslImpl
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
  rw [hsub] at hscImpl
  obtain ⟨b, hUnivIdentity_2⟩ := hslImpl.1 a
  obtain ⟨⟨-, shortInProof_3, -⟩, hRInProof_8, Φ₁, hΦ₁, -⟩ := id hUnivIdentity_2
  obtain ⟨C'', Φ₂, -, hPowEqMulLeOne, hiso2, hΦ₂, -, hn2, -⟩ :=
    (hAlgebraMapIdentity_8 K g (M' a).toMvPolynomialPolynomialConstBallData hRInProof_8.1).2.2.2.2.1 μ
  have hSubtypeIdentity_7 : (M' a).toMvPolynomialPolynomialConstBallData.OrderTacticData μ (D.toMvPolynomialPolynomialConstBallData.map O.subtype) :=
    ⟨hscImpl.1, fun j w => hscImpl.2 (Sum.inl (j, w))⟩
  have hD'' : D.toMvPolynomialPolynomialConstBallData.map O.subtype = C'' := cellHform_4.cIdentity_5 hSubtypeIdentity_7 hPowEqMulLeOne
  have hDn : D.SubMatrixLowRelEqCases := cellHform_4.hahnSeriesMapCoeff hinj D.toMvPolynomialPolynomialConstBallData (hD'' ▸ hn2 shortInProof_3)
  refine ⟨D, Φ₁.trans Φ₂, hDv, hDn, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.toMvPolynomialPolynomialConstBallData.subsemiringDep (D.toMvPolynomialPolynomialConstBallData.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [hD'']
    simpa using cellHform_4.subsemiringDepC aevalEqZero_7.cells.rootIff.genusInProof_2 hΦ₁.1 hiso2
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (cellHform_4.valueIdentity_12 μ _ _ (fun l => hscImpl.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro hUnivGtGood
    have hkerImpl_2 : IsLocalRing.maximalIdeal O = RingHom.ker ev := hkerImpl.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq hkerImpl_2).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq hkerImpl_2) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have hvImpl : (D.map ev).IsAdmissibleImpl := cellHform_4.isAdmissibleInProof_2 hPL hAlgebraMapIdentity_8 D hDv ev
    have := cellHform_4.notInPrime_2 hPL hAlgebraMapIdentity_8 (D.map ev) hvImpl
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) hUnivGtGood
    rw [cellHform_4.hIdentity, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have hcoefImpl : ∀ p, (M' a).evalIdentity_2 p = (D.evalIdentity_2 p : K) := by
      intro p
      have := hscImpl.2 p
      rw [cellHform_4.evalIdentityIdentity_4] at this
      simpa using this.symm
    have hcell : (M' a).cardLeDistBound ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨hRInProof_8.1.card, hRInProof_8.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have hOrderDistinct : D.cardLeDistBound = cell S := by
      rw [hS]; exact hscImpl.1
    have hdisc := hD.discr O D S finsuppSingle_53 hDv hDn hOrderDistinct
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).evalIdentity_2 ∘ co),
      (hD.formsImpl K M hform _).2 ⟨b, M' a, by show M.SmoothMatrixMembershipCondition (cell S) b (M' a); rw [hS]; exact hUnivIdentity_2,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, hcoefImpl]
      exact (D.evalIdentity_2 _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.evalIdentity_2 ∘ co) (Q.δ S l)) := by
        by_contra hnuImpl
        apply hl
        rw [← RingHom.mem_ker, hkerImpl]
        exact (IsLocalRing.mem_maximalIdeal _).2 hnuImpl
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).evalIdentity_2 ∘ co).2 = fun i => O.subtype (D.evalIdentity_2 (co i)) := by
        funext p
        simp [hcoefImpl]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
