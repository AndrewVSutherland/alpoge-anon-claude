import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open Cone GenusImpl NormalForms

variable {g n : ℕ}

private theorem subsemiringDepC_2 (hclImpl : GenusImpl.CoeffConditionAlgEquivCondition) {R : Type} [CommRing R] {C C' C'' : MvPolynomialPolynomialConstBallData R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.subsemiringDep C' μ Φ) (h' : C'.subsemiringDep C'' ν Ψ) : C.subsemiringDep C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hclImpl R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem subsemiringDepAlgEquiv_3 (hclImpl : GenusImpl.CoeffConditionAlgEquivCondition) {R : Type} [CommRing R] {C C' : MvPolynomialPolynomialConstBallData R g}
    (h : C.ring = C'.ring) : C.subsemiringDep C' 1 AlgEquiv.refl :=
  ⟨(hclImpl R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private def toFunMapOne {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem adjoinLeIffSubsetAdjoinLe (hb : IsAdmissibleCoeffCondition) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : MvPolynomialPolynomialConstBallData R g} (hA : A.IsAdmissibleImpl) (hB : B.IsAdmissibleImpl)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [MvPolynomialPolynomialConstBallData.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hCells := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) hCells).1 _).1 hmem
  have hinj : Function.Injective (toFunMapOne α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [toFunMapOne, MvPolynomialPolynomialConstBallData.map]

private theorem mvPolynomialIdentity_7 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem existsIsAdmissibleIsUnit (cells : TopIntSmulSubData) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (finsuppSingle_53 : IsUnit (small g : O')) {D : MvPolynomialPolynomialConstBallData O' g} (hD : D.IsAdmissibleImpl) :
    ∃ (D' : MvPolynomialPolynomialConstBallData O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.IsAdmissibleImpl ∧ D'.SubMatrixLowRelEqCases ∧ IsUnit D'.arithmeticEqMvPolynomial ∧ D.subsemiringDep D' 1 Φ := by
  have hb := cells.rootIff.genusInProof
  have hclImpl := cells.rootIff.genusInProof_2
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have hValueEqZero_33 := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, hPowBound_73, hring, hexact⟩ := cells.model O' K' g (D.map α) hg hValueEqZero_33
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ hValueEqZero_33).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have heq : D.ring = D₁.ring := le_antisymm (adjoinLeIffSubsetAdjoinLe hb α hα hD hPowBound_73 hring.ge)
    (adjoinLeIffSubsetAdjoinLe hb α hα hPowBound_73 hD hring.le)
  obtain ⟨b, D', aevalElim_16⟩ := cells.mulEqMapMatrix O' g D₁ hg finsuppSingle_53 hPowBound_73 hexact
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := aevalElim_16
  have h := subsemiringDepC_2 hclImpl (subsemiringDepAlgEquiv_3 hclImpl heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : CellData R g n) :
    (M.map ρ).evalIdentity_2 = ρ ∘ M.evalIdentity_2 := by
  funext p
  cases p <;> rfl

private theorem arithmeticGeneratorsConditionEq_2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : CellData R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem arithmeticGeneratorsCondition_4 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : CellData R g n}
    (h : M.IsSmoothIsSaturatedCondition) : (M.map ρ).IsSmoothIsSaturatedCondition := by
  intro L _ _ ρ₀
  rw [arithmeticGeneratorsConditionEq_2]
  simpa using h L (ρ₀.comp ρ)

private theorem isForm_2 (hb : IsAdmissibleCoeffCondition) (hml : IsAdmissibleSubsemiringDepCondition) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : CellData R g n} {S₀ : Finset ℕ} (h : M.IsFormImpl S₀) : (M.map ρ).IsFormImpl S₀ :=
  ⟨⟨((hb R g M.toMvPolynomialPolynomialConstBallData h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.toMvPolynomialPolynomialConstBallData h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem evalIdentityEqEvalIff {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → CardCarrier n}
    {cell : Fin Q.r → Finset ℕ} (hQ : DenMinpolyCondition g n S₀ Q co cell) {M M' : CellData L g n} {μ : Lˣ}
    (hs : M.OrderTacticData μ M') : M'.evalIdentity_2 ∘ co = Q.evalIff (μ : L) (M.evalIdentity_2 ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.evalIff]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem unitsInProof_2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : CellData R g n}
    {μ : Rˣ} (hs : M.OrderTacticData μ M') : (M.map ρ).OrderTacticData (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [evalIdentityIdentity_4, evalIdentityIdentity_4, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem mulAssocUnits {R : Type} [CommRing R] {M M' : CellData R g n} {μ : Rˣ} (hs : M.OrderTacticData μ M') :
    M'.OrderTacticData μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem evalIffMemForms (hml : IsAdmissibleSubsemiringDepCondition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → CardCarrier n} {cell : Fin Q.r → Finset ℕ} (hQ : DenMinpolyCondition g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : CellData L g n} (hM : M.IsFormImpl S₀) (hM' : M'.IsFormImpl S₀) {μ : Lˣ} (hs : M.OrderTacticData μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.formsImpl (M.evalIdentity_2 ∘ co)) :
    (z.1, Q.evalIff (μ : L) z.2) ∈ Q.formsImpl (M'.evalIdentity_2 ∘ co) := by
  obtain ⟨b, D, aevalElim_16, hDz⟩ := (hQ.formsImpl L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg aevalElim_16.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs aevalElim_16
  refine (hQ.formsImpl L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact evalIdentityEqEvalIff hQ hDs

private theorem evalIdentity_197 (hb : IsAdmissibleCoeffCondition) (hml : IsAdmissibleSubsemiringDepCondition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → CardCarrier n} {cell : Fin Q.r → Finset ℕ} (hQ : DenMinpolyCondition g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : CellData E g n} (hM : M.IsFormImpl S₀) (hM' : M'.IsFormImpl S₀) {μ : Eˣ} (hs : M.OrderTacticData μ M')
    (h : Q.LowOrbitRangeActionData (M.evalIdentity_2 ∘ co)) : Q.LowOrbitRangeActionData (M'.evalIdentity_2 ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← evalIdentityIdentity_4] at hz
  have h1 := evalIffMemForms hml hg hQ (isForm_2 hb hml hg ρ hM') (isForm_2 hb hml hg ρ hM)
    (mulAssocUnits (unitsInProof_2 ρ hs)) hz
  rw [evalIdentityIdentity_4, Function.comp_assoc] at h1
  obtain ⟨z', hz', hzzImpl⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.evalIff (μ : E) z'.2), evalIffMemForms hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hzzImpl
  refine Prod.ext e1 (funext fun p => ?_)
  have e3Impl := congrFun e2 p
  simp only [System.evalIff, Function.comp_apply, map_mul, map_zpow₀] at e3Impl ⊢
  rw [← e3Impl]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem coreCell : ArithmeticGeneratorsCondition_10 := by
  intro coreInProof_3 hplImpl hml _ g n S₀ Q co cell hg hQ F _ _ M S hM hgood E _ _ _ _ hsplit v hvImpl hW
  have hb := coreInProof_3.cells.rootIff.genusInProof
  have hvu : v ∈ CoversAndRothBounds.aevalEqZero_3 E (Set.univ : Set (FinitePlace F)) := by
    rw [((coreInProof_3.sumsImpl.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ CoversAndRothBounds.aevalEqZero_3 E {w} := ⟨w, rfl, hw⟩
  have hwS : w ∉ S := fun hwS => hvImpl ⟨w, hwS, hw⟩
  have hcomp := (coreInProof_3.sumsImpl.2.2.1 F E).2.2 w v hvw
  have hSmallNeFactorialNeZero : small g ≠ 0 := Nat.factorial_ne_zero _
  have hSmallEqHcomp : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.addLtCard.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, hDd, hiso⟩ := hgood w hwS
  have hIsUnitEqBy_13 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, hSmallEqHcomp, inv_one]
    · simp [hSmallNeFactorialNeZero]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, hvalImpl⟩ :=
    coreInProof_3.formallyUnramifiedLocalization F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have valuationInProof_94 : (D.map ρ).IsAdmissibleImpl := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have hIsUnitIdentity_12 : IsUnit (small g : O') := by simpa using hIsUnitEqBy_13.map ρ
  obtain ⟨Dc, Φ, hDrestrict, hHDrestrictCore_3, hHDrestrictCore_2, hHDrestrictCore⟩ := existsIsAdmissibleIsUnit (K' := K') coreInProof_3.cells hg hIsUnitIdentity_12 valuationInProof_94.1
  have hpts : ∀ i, ∃ p', IsPointInProof Dc p' ∧ ∀ j, (D.map ρ).val i j = valueImpl p' (Φ ((D.map ρ).f j)) := fun i =>
    (((hplImpl O' g (D.map ρ).toMvPolynomialPolynomialConstBallData valuationInProof_94.1).2 _ (valuationInProof_94.2 i)).2.2.2.2.2 Dc 1 Φ hDrestrict hHDrestrictCore).1.exists
  choose idealSpan hpvImpl using hpts
  let mkSingle : CellData O' g n := ⟨Dc, idealSpan⟩
  have isHomogeneousTotalDegree_4 : mkSingle.IsAdmissibleImpl := ⟨hDrestrict, fun i => (hpvImpl i).1⟩
  have hSubsemiringDepIdentity_3 : (D.map ρ).subsemiringDep mkSingle 1 Φ := ⟨hHDrestrictCore, fun i j => (hpvImpl i).2 j⟩
  have hMkSingleIdentity_2 : mkSingle.IsSmoothIsSaturatedCondition :=
    ((hml O' g n (D.map ρ) hg valuationInProof_94).2.2.2.1 mkSingle 1 Φ isHomogeneousTotalDegree_4 hSubsemiringDepIdentity_3).2.1 (arithmeticGeneratorsCondition_4 ρ hDd)
  obtain ⟨Sc, hSc⟩ : mkSingle.cardLeDistBound ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨hDrestrict.card, hDrestrict.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (mkSingle.evalIdentity_2 ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' mkSingle Sc hIsUnitIdentity_12 isHomogeneousTotalDegree_4 hHDrestrictCore_3 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with hOneBound_25
    have hic := (hMkSingleIdentity_2 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra hnuImpl
    apply hl
    have hm : MvPolynomial.aeval (mkSingle.evalIdentity_2 ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 hnuImpl
    rw [hOneBound_25, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, hCells_13, hContradiction_3⟩ := (hml F g n M hg hM.2).2.1 μ
  have hIsFormIdentity_2 : M₁.IsFormImpl S₀ := hContradiction_3 S₀ hM
  have hCells_2 := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have hCells_5 := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨hCells_16, ha⟩ := hCells_2.2.2 M₁ μ Φ₁ hM₁ hCells_13
  have hMem_2 : (D.map O.subtype).IsAdmissibleImpl := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨hHb, hb'⟩ := hCells_2.2.2 _ μ Ψ hMem_2 hiso
  rw [arithmeticGeneratorsConditionEq_2, ← hθ, ← arithmeticGeneratorsConditionEq_2] at hb'
  have hCells_11 := ((hml O' g n (D.map ρ) hg valuationInProof_94).2.2.2.2.2.2 L σ)
  obtain ⟨codRestrictToSubsemiring, hc⟩ := hCells_11.2.2 mkSingle 1 Φ isHomogeneousTotalDegree_4 hSubsemiringDepIdentity_3
  have hMkSingleIdentity_3 := ((hml O' g n mkSingle hg isHomogeneousTotalDegree_4).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg hCells_2.1).2.2.2.1 _ _ _ hCells_5.1 ha).1
  have hL1Impl := ((hml L g n (M₁.map κ) hg hCells_5.1).2.2.2.1 _ _ _ hCells_2.1 ha').2.2.2 _ _ _ hCells_11.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg hCells_5.1).2.2.2.1 _ _ _ hCells_11.1 hL1Impl).2.2.2 _ _ _ hMkSingleIdentity_3 hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have hIsFormIdentity := isForm_2 hb hml hg κ hIsFormIdentity_2
  have hIsUnitEqCastNeZero : IsUnit (small g : L) := (Nat.cast_ne_zero.2 hSmallNeFactorialNeZero).isUnit
  have hTIdentity_2 := (hb O' g Dc hDrestrict).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, hCoeffMemL_2⟩ := (coreInProof_3.cells.extensionsInProof_2 L g (M₁.map κ).toMvPolynomialPolynomialConstBallData hg hIsUnitEqCastNeZero hIsFormIdentity.1.1).2
    (mkSingle.map σ).toMvPolynomialPolynomialConstBallData _ hTIdentity_2.1 hL.1 (hTIdentity_2.2.2.1 hHDrestrictCore_3).1
  have hCellEqBy : (M₁.map κ).SmoothMatrixMembershipCondition (cell Sc) bL (mkSingle.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, hTIdentity_2.2.2.1 hHDrestrictCore_3, ?_⟩, hMkSingleIdentity_3, _, hL, hCoeffMemL_2⟩
    show IsUnit (Dc.map σ).arithmeticEqMvPolynomial
    rw [hTIdentity_2.2.1]
    exact hHDrestrictCore_2.map σ
  have hMkSingleIdentity : (Sc, (mkSingle.map σ).evalIdentity_2 ∘ co) ∈ Q.formsImpl ((M₁.map κ).evalIdentity_2 ∘ co) :=
    (hQ.formsImpl L _ hIsFormIdentity _).2 ⟨bL, mkSingle.map σ, hCellEqBy, rfl⟩
  rw [evalIdentityIdentity_4 κ M₁, Function.comp_assoc] at hMkSingleIdentity
  have hAlgebraMapEqBy_34 : Q.LowOrbitRangeActionData ((M.map (algebraMap F E)).evalIdentity_2 ∘ co) := by
    rw [evalIdentityIdentity_4, Function.comp_assoc]; exact hsplit
  have hCardEqMinIndexCard := evalIdentity_197 hb hml hg hQ (isForm_2 hb hml hg (algebraMap F E) hM)
    (isForm_2 hb hml hg (algebraMap F E) hIsFormIdentity_2) (unitsInProof_2 (algebraMap F E) hs) hAlgebraMapEqBy_34
  rw [evalIdentityIdentity_4, Function.comp_assoc] at hCardEqMinIndexCard
  obtain ⟨z, hz, hzzImpl⟩ := hCardEqMinIndexCard L ι _ hMkSingleIdentity
  obtain ⟨hz1Impl, hz2⟩ := Prod.mk.inj hzzImpl
  have hAlgebraMapIdentity_43 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (mkSingle.evalIdentity_2 (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (evalIdentityIdentity_4 σ mkSingle) (co p))
  have hx : Q.evalIff (μ : F) (M.evalIdentity_2 ∘ co) = M₁.evalIdentity_2 ∘ co := (evalIdentityEqEvalIff hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((hvalImpl _ _ (hAlgebraMapIdentity_43 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (mkSingle.evalIdentity_2 ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have hAlgebraMapEqPowerSeries : ι a = τ (algebraMap O' K' u) := by
      rw [mvPolynomialIdentity_7, ← hz1Impl, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [mvPolynomialIdentity_7, evalIdentityIdentity_4]
      rfl
    have ha1Impl : v a ≤ 1 := ((hvalImpl _ _ hAlgebraMapEqPowerSeries).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hAlgebraMapEqPowerSeries
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero hAlgebraMapEqPowerSeries.symm
    have hAlgebraMapIdentity_97 : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, hAlgebraMapEqPowerSeries]
    have hai : v a⁻¹ ≤ 1 := ((hvalImpl _ _ hAlgebraMapIdentity_97).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have hprodImpl : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm ha1Impl (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (hAlgebraMapIdentity_43 p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (hvalImpl a b hb.symm).2

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
