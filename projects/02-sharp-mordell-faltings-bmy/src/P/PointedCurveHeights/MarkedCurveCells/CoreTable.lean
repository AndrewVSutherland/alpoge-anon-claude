import P.PointedCurveHeights.MarkedCurveCells.TableLinear

open scoped LaurentSeries
open MvPolynomial

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open Cone

variable {g n : ℕ}

private lemma isUnitGenus (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (GenusImpl.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma isUnitGenus_3 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (GenusImpl.small g : L) = 1) : IsUnit (GenusImpl.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma isUnitGenus_2 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (GenusImpl.small g : O) := by
  have hNeInProof : (GenusImpl.small g : L) ≠ 0 := (isUnitGenus L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(GenusImpl.small g : L)⁻¹, by simpa using h (GenusImpl.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [hNeInProof]

private lemma arithmeticGeneratorsConditionEq {R R' : Type} [CommRing R] [CommRing R'] (C : GenusImpl.MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma cIdentity_18 {R : Type} [CommRing R] {C C' : GenusImpl.MvPolynomialPolynomialConstBallData R g} (hg : C.cardLeDistBound = C'.cardLeDistBound)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [GenusImpl.MvPolynomialPolynomialConstBallData.c] using hc j (n + j)

private lemma cIdentity_57 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : GenusImpl.MvPolynomialPolynomialConstBallData R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.cardLeDistBound = C'.cardLeDistBound := by simpa [GenusImpl.MvPolynomialPolynomialConstBallData.map] using congrArg GenusImpl.MvPolynomialPolynomialConstBallData.cardLeDistBound h
  exact cIdentity_18 hg fun j w => hρ (by rw [← arithmeticGeneratorsConditionEq, ← arithmeticGeneratorsConditionEq, h])

private lemma injectiveRingHom {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : CellData R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.toMvPolynomialPolynomialConstBallData = M'.toMvPolynomialPolynomialConstBallData := cIdentity_57 hρ (congrArg CellData.toMvPolynomialPolynomialConstBallData h)
  have hvImpl : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg CellData.val h) i) j)
  cases M
  cases M'
  simp only at hc hvImpl
  subst hc hvImpl
  rfl

private lemma evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] (M : CellData R g n) (ρ : R →+* R') (p : CardCarrier n) :
    (M.map ρ).evalIdentity_2 p = ρ (M.evalIdentity_2 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma subsemiringDepAlgEquiv (cells : GenusImpl.NormalForms.TopIntSmulSubData) {R : Type} [CommRing R] (C : GenusImpl.MvPolynomialPolynomialConstBallData R g) :
    C.subsemiringDep C 1 AlgEquiv.refl :=
  ⟨(cells.rootIff.genusInProof_2 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma subsemiringDep_26 (cells : GenusImpl.NormalForms.TopIntSmulSubData) {R : Type} [CommRing R] {C D D' : GenusImpl.MvPolynomialPolynomialConstBallData R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.subsemiringDep D 1 Φ) (h' : C.subsemiringDep D' 1 Ψ) : D.subsemiringDep D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.rootIff.genusInProof_2 R).2 1).2 Φ h.1
  have hc' := ((cells.rootIff.genusInProof_2 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma oneGt_7 {R : Type} [CommRing R] {M : CellData R g n} (h : M.IsSmoothIsSaturatedCondition) :
    M.toMvPolynomialPolynomialConstBallData.IsAlgClosedCondition fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma hahnSeriesSingle (cells : GenusImpl.NormalForms.TopIntSmulSubData) (tableInProof : IsAdmissibleSubsemiringDepCondition) {L : Type} [Field L] [CharZero L]
    {M : CellData L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.IsFormImpl S) : M.SmoothMatrixMembershipCondition S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, hMV⟩ := hM
  have hfnImpl : M.instMulIdentityCard (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [GenusImpl.MvPolynomialPolynomialConstBallData.instMulIdentityCard, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, subsemiringDepAlgEquiv cells M.toMvPolynomialPolynomialConstBallData, hfnImpl⟩, hN,
    (cells.normalForm L g M.toMvPolynomialPolynomialConstBallData hg (isUnitGenus L g) hV hE).1⟩, hMV, AlgEquiv.refl,
    (tableInProof L g n M hg hMV).1, hfnImpl⟩

private lemma iffNotNotCardEqZero (cells : GenusImpl.NormalForms.TopIntSmulSubData) (nestedInProof_4 : GenusImpl.ScaleAlgebraMapCondition) {L : Type} [Field L]
    {D : GenusImpl.MvPolynomialPolynomialConstBallData L g} (hg : 0 < g) (hD : D.IsAdmissibleImpl) (hδ : D.IsAlgClosedCondition fun _ : Unit => 1) : ¬ D.notInPrime := fun hb =>
  (nestedInProof_4 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.constantInProof L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma valuationLtOne_75 (maximal : GenusImpl.AlgHomFilterCondition) (nestedInProof_4 : GenusImpl.ScaleAlgebraMapCondition) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (GenusImpl.small g : O)) {D₀ : GenusImpl.MvPolynomialPolynomialConstBallData O g}
    {D' : GenusImpl.MvPolynomialPolynomialConstBallData L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.IsAdmissibleImpl) (hδ : D₀.IsAlgClosedCondition fun _ : Unit => 1)
    (hV : D'.IsAdmissibleImpl) (hN : D'.SubMatrixLowRelEqCases) (hiso : (D₀.map O.subtype).subsemiringDep D' 1 Φ) :
    ∃ q ∈ GenusImpl.icc_3 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (nestedInProof_4 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma hNCells (cells : GenusImpl.NormalForms.TopIntSmulSubData) {R : Type} [CommRing R] {M M' : CellData R g n} {μ : Rˣ}
    (hV : M.toMvPolynomialPolynomialConstBallData.IsAdmissibleImpl) (hN : M.SubMatrixLowRelEqCases) (h : M.OrderTacticData μ M') : M'.SubMatrixLowRelEqCases := by
  obtain ⟨C', -, -, hscImpl, -, -, -, hN', -⟩ := (cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hV).2.2.2.2.1 μ
  have hC : M'.toMvPolynomialPolynomialConstBallData = C' := cIdentity_18 (h.1.trans hscImpl.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [CellData.evalIdentity_2, Sum.elim_inl, CardCarrier.expBound] at hj
    rw [hj, hscImpl.2]
  have hC' : C'.SubMatrixLowRelEqCases := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma expBoundLePow {p : CardCarrier n} (hp : p ∈ rangeIccInProof g n) : p.expBound.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [rangeIccInProof, Finset.inl_mem_disjSum] at hp
    simp only [GenusImpl.rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [CardCarrier.expBound, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [rangeIccInProof, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [CardCarrier.expBound, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma logPos_5 (hg : 0 < g) {p : CardCarrier n} (hp : p ∈ icc_3 g n) : 0 < p.expBound := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [icc_3, Finset.inl_mem_disjSum] at hp
    simp only [GenusImpl.icc_3, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [CardCarrier.expBound, Sum.elim_inl]
    omega
  · rw [icc_3, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [CardCarrier.expBound, Sum.elim_inr]
    omega

private lemma existsIsAlgClosedSubring {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → CardCarrier n} {cell : Fin Q.r → Finset ℕ}
    (hQ : DenMinpolyCondition g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ GenusImpl.icc_3 g) : ∃ p ∈ Q.metricStrictBound, co p = Sum.inl q := by
  have hq' : (Sum.inl q : CardCarrier n) ∈ rangeIccInProof g n := by
    rw [rangeIccInProof, Finset.inl_mem_disjSum]
    simp only [GenusImpl.icc_3, GenusImpl.rangeIccInProof, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : CardCarrier n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, icc_3, Finset.inl_mem_disjSum]
  exact hq

theorem coreTable : ArithmeticGeneratorsCondition_28 := by
  intro coreInProof_3 tableInProof table g n S₀ Q co cell hg hQ
  have cells := coreInProof_3.cells
  have hwt : ∀ p, Q.wt p = (co p).expBound := hQ.box.2.1
  have hcell : ∀ p, co p ∈ rangeIccInProof g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.addLtCard.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.addLtCard.1, GenusImpl.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (expBoundLePow (hcell p)))
    · rw [hwt]
      exact logPos_5 hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have hgood : M.IsSmoothIsSaturatedCondition := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have hframesInProof := tableInProof L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.formsImpl L M hM (Q.base, M.evalIdentity_2 ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact hahnSeriesSingle cells tableInProof hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases hcoImpl : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [hcoImpl] at hp
        simp only [CardCarrier.expBound, Sum.elim_inl, CellData.evalIdentity_2] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.cardLeDistBound
          · left
            simp [GenusImpl.MvPolynomialPolynomialConstBallData.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [GenusImpl.MvPolynomialPolynomialConstBallData.c, h, zero_sub]
            simpa using hM.1.1.mvPolynomialEqCoeff _ hj _ hj
      · have hk := hcell p
        rw [hcoImpl, rangeIccInProof, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [hcoImpl] at hp
        simp only [CardCarrier.expBound, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.formsImpl L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have hDV : D.IsAdmissibleImpl := hD.2.1
      have hNormLeD : D.toMvPolynomialPolynomialConstBallData.IsAlgClosedCondition fun _ : Unit => 1 :=
        oneGt_7 ((hframesInProof.2.2.2.1 D 1 Φ hDV hΦ).2.1 hgood)
      by_contra hNeInProof
      push Not at hNeInProof
      refine iffNotNotCardEqZero cells coreInProof_3.scale hg hDV.1 hNormLeD
        ((cells.constantInProof L g D.toMvPolynomialPolynomialConstBallData hg hDV.1).2.1 (isUnitGenus L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := existsIsAlgClosedSubring hQ hq
      have h0 := hNeInProof p hp
      rw [← hz] at h0
      simpa [CellData.evalIdentity_2, hcop] using h0
    · obtain ⟨M', Φ, hIsAdmissibleIdentity_2, hscImpl, hiso, hform⟩ := hframesInProof.2.1 (Units.mk0 μ hμ)
      have hcoImpl : M'.evalIdentity_2 ∘ co = Q.evalIff μ (M.evalIdentity_2 ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.evalIff, hscImpl.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hIsFormEqHform_2 : M'.IsFormImpl S₀ := hform S₀ hM
      have hINeRange : M'.IsSmoothIsSaturatedCondition := (hframesInProof.2.2.2.1 M' _ Φ hIsAdmissibleIdentity_2 hiso).2.1 hgood
      refine ⟨hcoImpl ▸ ((table g n S₀ Q co cell hg hQ L).1 M' hIsFormEqHform_2).1.2 hINeRange, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.formsImpl L M hM z).1 hz
      obtain ⟨D', -, -, hTableUnits, -⟩ := (tableInProof L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := hframesInProof.2.2.2.2.1 _ M' D D' (cell z.1) b hscImpl hTableUnits hD
      rw [← hcoImpl]
      refine (hQ.formsImpl L M' hIsFormEqHform_2 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.evalIff, hTableUnits.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v hvImpl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.normLePadicAlgCl L M S b hM hS v hvImpl
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.formsImpl L M hM z).1 hz
    rw [hQ.addLtCard.1] at hW
    have hs : IsUnit (GenusImpl.small g : O) := isUnitGenus_3 hW
    have hMem_2 : ∀ p, D.evalIdentity_2 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have finiteIndexInProof_17 := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, hmapImpl, hiff⟩ := finiteIndexInProof_17.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 hMem_2
    have hδ₀ : D₀.IsSmoothIsSaturatedCondition := hiff.1 (by rw [hz2]; exact hl)
    have hSubtypeIdentity_15 : D₀.toMvPolynomialPolynomialConstBallData.map O.subtype = D.toMvPolynomialPolynomialConstBallData := congrArg CellData.toMvPolynomialPolynomialConstBallData hmapImpl
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := valuationLtOne_75 coreInProof_3.maximal coreInProof_3.scale hg hs h₀.1 (oneGt_7 hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [hSubtypeIdentity_15]; exact subsemiringDepAlgEquiv cells D.toMvPolynomialPolynomialConstBallData)
      obtain ⟨p, hp, hcop⟩ := existsIsAlgClosedSubring hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [CellData.evalIdentity_2, hcop] using hMem_2 p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, CellData.evalIdentity_2, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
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
      have hTableIdentity_3 := tableInProof L g n D hg hD.2.1
      obtain ⟨D', -, hRestrictIdealEqCoordIdeal, hTableUnits, -⟩ := hTableIdentity_3.2.1 (Units.mk0 η hValueNonneg_21)
      obtain ⟨E, Ψ, hEV, hLogEqBy_55, hTable_3, -⟩ := (tableInProof O g n D₀ hg h₀).2.1 u
      have hTableIdentity : E.IsSmoothIsSaturatedCondition := ((tableInProof O g n D₀ hg h₀).2.2.2.1 E u Ψ hEV hTable_3).2.1 hδ₀
      have hc : D'.evalIdentity_2 ∘ co = Q.evalIff η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.evalIff, hTableUnits.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hEvalIdentityIdentity_6 : ∀ p, D'.evalIdentity_2 (co p) ∈ O := fun p => by
        have h : (D'.evalIdentity_2 ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, hMvPolynomialIdentity_32, hHDInProof⟩ := finiteIndexInProof_17.2.2 O D' z.1 hs hRestrictIdealEqCoordIdeal (hNCells cells hD.2.1.1 hD.1.2.1 hTableUnits)
        (hTableUnits.1.trans hD.1.1.2.2.1) hEvalIdentityIdentity_6
      have hEEqAlgebraMap : E.map O.subtype = D' := by
        refine hTableIdentity_3.2.2.1 (Units.mk0 η hValueNonneg_21) _ _ ⟨?_, fun p => ?_⟩ hTableUnits
        · rw [← hmapImpl]
          exact hLogEqBy_55.1
        · rw [← hmapImpl, evalIdentityIdentity_4, evalIdentityIdentity_4, hLogEqBy_55.2, map_mul, hpowImpl, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hEE : E' = E := injectiveRingHom (ρ := O.subtype) Subtype.val_injective (hMvPolynomialIdentity_32.trans hEEqAlgebraMap.symm)
      rw [hEE] at hHDInProof
      rw [← hc]
      exact hHDInProof.2 hTableIdentity
  · rintro L _ _ x O hx hValuationIff_3 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.formsImpl L M hM z).1 hz
    obtain ⟨b', D', hD', hLogEqBy_12⟩ := (hQ.formsImpl L M hM z').1 hz'
    have hs : IsUnit (GenusImpl.small g : O) := isUnitGenus_2 hValuationIff_3
    have hMem_2 : ∀ p, D.evalIdentity_2 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, hmapImpl, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 hMem_2
    have hδ₀ : D₀.IsSmoothIsSaturatedCondition := hiff.1 (by rw [hz2]; exact hl)
    have hSubtypeIdentity_15 : D₀.toMvPolynomialPolynomialConstBallData.map O.subtype = D.toMvPolynomialPolynomialConstBallData := congrArg CellData.toMvPolynomialPolynomialConstBallData hmapImpl
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := valuationLtOne_75 coreInProof_3.maximal coreInProof_3.scale hg hs h₀.1 (oneGt_7 hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [hSubtypeIdentity_15]; exact subsemiringDep_26 cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := existsIsAlgClosedSubring hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← hLogEqBy_12]
    simpa [CellData.evalIdentity_2, hcop] using not_lt.1 hnot

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
