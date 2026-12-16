import P.PointedCurveHeights.CellHeightBounds.MaximalCells

open scoped LaurentSeries
open MvPolynomial

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open NormalForms Cone

variable {g : ℕ}

private lemma isUnitGenus (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma isUnitGenus_3 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma isUnitGenus_2 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have hNeInProof : (small g : L) ≠ 0 := (isUnitGenus L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [hNeInProof]

private lemma arithmeticGeneratorsConditionEq {R R' : Type} [CommRing R] [CommRing R'] (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma cIdentity_18 {R : Type} [CommRing R] {C C' : MvPolynomialPolynomialConstBallData R g} (hg : C.cardLeDistBound = C'.cardLeDistBound)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [MvPolynomialPolynomialConstBallData.c] using hc j (n + j)

private lemma injectiveRingHom {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : MvPolynomialPolynomialConstBallData R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.cardLeDistBound = C'.cardLeDistBound := by simpa [MvPolynomialPolynomialConstBallData.map] using congrArg MvPolynomialPolynomialConstBallData.cardLeDistBound h
  exact cIdentity_18 hg fun j w => hρ (by rw [← arithmeticGeneratorsConditionEq, ← arithmeticGeneratorsConditionEq, h])

private lemma subsemiringDepAlgEquiv (cells : TopIntSmulSubData) {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) : C.subsemiringDep C 1 AlgEquiv.refl :=
  ⟨(cells.rootIff.genusInProof_2 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma hahnSeriesSingle (cells : TopIntSmulSubData) {L : Type} [Field L] [CharZero L] {C : MvPolynomialPolynomialConstBallData L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.IsFormImpl S) : C.SmoothMatrixMembershipCondition S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, subsemiringDepAlgEquiv cells C, ?_⟩, hN, ?_⟩
  · simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (isUnitGenus L g) hV hE).1

private lemma subsemiringDep_26 (cells : TopIntSmulSubData) {R : Type} [CommRing R] {C D D' : MvPolynomialPolynomialConstBallData R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.subsemiringDep D 1 Φ) (h' : C.subsemiringDep D' 1 Ψ) : D.subsemiringDep D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.rootIff.genusInProof_2 R).2 1).2 Φ h.1
  have hc' := ((cells.rootIff.genusInProof_2 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma iffNotNotCardEqZero (cells : TopIntSmulSubData) (nestedInProof_4 : ScaleAlgebraMapCondition) {L : Type} [Field L] {D : MvPolynomialPolynomialConstBallData L g} (hg : 0 < g)
    (hD : D.IsAdmissibleImpl) (hδ : D.IsAlgClosedCondition fun _ : Unit => 1) : ¬ D.notInPrime := fun hb =>
  (nestedInProof_4 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.constantInProof L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma valuationLtOne_75 (maximal : AlgHomFilterCondition) (nestedInProof_4 : ScaleAlgebraMapCondition) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : MvPolynomialPolynomialConstBallData O g} {D' : MvPolynomialPolynomialConstBallData L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.IsAdmissibleImpl) (hδ : D₀.IsAlgClosedCondition fun _ : Unit => 1) (hV : D'.IsAdmissibleImpl) (hN : D'.SubMatrixLowRelEqCases)
    (hiso : (D₀.map O.subtype).subsemiringDep D' 1 Φ) : ∃ q ∈ icc_3 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (nestedInProof_4 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma existsIsAlgClosedSubring {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : DenMinpolyCondition g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ icc_3 g) : ∃ p ∈ Q.metricStrictBound, co p = q := by
  have hq' : q ∈ (rangeIccInProof g : Set (ℕ × ℤ)) := by
    simp only [icc_3, rangeIccInProof, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma isAdmissibleEqRange {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : DenMinpolyCondition g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.IsPointInProof x) :
    ∃ C : MvPolynomialPolynomialConstBallData L g, C.IsFormImpl S₀ ∧ C.imLmEqReLm co = x :=
  (hQ.point L x).1 hx.1

theorem cellsMaximal : ArithmeticGenusCondition_20 := by
  intro cells maximal nestedInProof_4 primeConditionDepCoeff g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ rangeIccInProof g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.addLtCard.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.addLtCard.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [icc_3, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := isAdmissibleEqRange hQ hx
    have hMem_35 : C.IsAlgClosedCondition fun _ : Unit => 1 := ((primeConditionDepCoeff g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.formsImpl L C hC (Q.base, C.imLmEqReLm co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact hahnSeriesSingle cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.cardLeDistBound
        · left
          simp [MvPolynomialPolynomialConstBallData.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [MvPolynomialPolynomialConstBallData.c, h, zero_sub]
          simpa using hC.1.mvPolynomialEqCoeff _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.formsImpl L C hC z).1 hz
      have hDV := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have hNormLeD := (nestedInProof_4 L g C D hg hC.1).2.1 1 Φ hDV hΦ hMem_35
      by_contra hNeInProof
      push Not at hNeInProof
      refine iffNotNotCardEqZero cells nestedInProof_4 hg hDV hNormLeD ((cells.constantInProof L g D hg hDV).2.1 (isUnitGenus L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := existsIsAlgClosedSubring hQ hq
      rw [← hz] at hNeInProof
      exact hNeInProof p hp
    · obtain ⟨C', Φ, hCells_18, hscImpl, hiso, -, -, hN, hE⟩ :=
        (cells.rootIff.genusInProof L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have hcoImpl : C'.imLmEqReLm co = Q.evalIff μ (C.imLmEqReLm co) := by
        funext p
        simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, System.evalIff, hscImpl.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hIsFormIdentity_3 : C'.IsFormImpl S₀ := ⟨hCells_18, hE hC.2.1, hN hC.2.2.1, hscImpl.1.trans hC.2.2.2⟩
      have hNestedIdentity := (nestedInProof_4 L g C C' hg hC.1).2.1 _ Φ hCells_18 hiso hMem_35
      refine ⟨hcoImpl ▸ ((primeConditionDepCoeff g S₀ Q co cell hg hQ L).1 C' hIsFormIdentity_3).1.2 hNestedIdentity, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.formsImpl L C hC z).1 hz
      obtain ⟨D', Ψ, hRestrictIdealEqCoordIdeal, hTableUnits, -⟩ := (cells.rootIff.genusInProof L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (nestedInProof_4 L g C D hg hC.1).1 _ C' D' _ b hscImpl hTableUnits hD
      rw [← hcoImpl]
      refine (hQ.formsImpl L C' hIsFormIdentity_3 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, System.evalIff, hTableUnits.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v hvImpl
    obtain ⟨C, hC, rfl⟩ := isAdmissibleEqRange hQ hx
    exact hQ.normLePadicAlgCl L C S b hC hS v hvImpl
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := isAdmissibleEqRange hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.formsImpl L C hC z).1 hz
    rw [hQ.addLtCard.1] at hW
    have hs : IsUnit (small g : O) := isUnitGenus_3 hW
    have hMem_2 : ∀ p, D.imLmEqReLm co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, hmapImpl, hiff⟩ :=
      (primeConditionDepCoeff g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 hMem_2
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := valuationLtOne_75 maximal nestedInProof_4 hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [hmapImpl]; exact subsemiringDepAlgEquiv cells D)
      obtain ⟨p, hp, rfl⟩ := existsIsAlgClosedSubring hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (hMem_2 p)) (not_lt.1 hnot)
    · have hValueNonneg_21 : η ≠ 0 := by
        rintro rfl
        simp at hη
      have valuationSubringAlgebraicClosure : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, valuationSubringAlgebraicClosure⟩).2 hη
      have hpowImpl : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      obtain ⟨D', -, hRestrictIdealEqCoordIdeal, hTableUnits, -, -, -, hN', -⟩ :=
        (cells.rootIff.genusInProof L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η hValueNonneg_21)
      obtain ⟨E, Ψ, hEV, hLogEqBy_55, hTable_3, -⟩ := (cells.rootIff.genusInProof O g D₀ h₀).2.2.2.2.1 u
      have hTableIdentity := (nestedInProof_4 O g D₀ E hg h₀).2.1 u Ψ hEV hTable_3 hδ₀
      have hc : D'.imLmEqReLm co = Q.evalIff η z.2 := by
        rw [← hz2]
        funext p
        simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, System.evalIff, hTableUnits.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hEvalIdentityIdentity_6 : ∀ p, D'.imLmEqReLm co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, hMvPolynomialIdentity_32, hHDInProof⟩ :=
        (primeConditionDepCoeff g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs hRestrictIdealEqCoordIdeal (hN' hD.2.1) (hTableUnits.1.trans hD.1.2.2.1) hEvalIdentityIdentity_6
      have hEEqAlgebraMap : E.map O.subtype = D' := by
        refine cIdentity_18 ?_ fun j w => ?_
        · rw [hTableUnits.1, ← hmapImpl]
          exact hLogEqBy_55.1
        · rw [arithmeticGeneratorsConditionEq, hLogEqBy_55.2, map_mul, hpowImpl, ← arithmeticGeneratorsConditionEq, hmapImpl, hTableUnits.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hEE : E' = E := injectiveRingHom (ρ := O.subtype) Subtype.val_injective (hMvPolynomialIdentity_32.trans hEEqAlgebraMap.symm)
      rw [hEE] at hHDInProof
      rw [← hc]
      exact hHDInProof.2 hTableIdentity
  · rintro L _ _ x O hx hValuationIff_3 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := isAdmissibleEqRange hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.formsImpl L C hC z).1 hz
    obtain ⟨b', D', hD', hLogEqBy_12⟩ := (hQ.formsImpl L C hC z').1 hz'
    have hs : IsUnit (small g : O) := isUnitGenus_2 hValuationIff_3
    have hMem_2 : ∀ p, D.imLmEqReLm co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, hmapImpl, hiff⟩ :=
      (primeConditionDepCoeff g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 hMem_2
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := valuationLtOne_75 maximal nestedInProof_4 hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [hmapImpl]; exact subsemiringDep_26 cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := existsIsAlgClosedSubring hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← hLogEqBy_12]
    exact not_lt.1 hnot

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
