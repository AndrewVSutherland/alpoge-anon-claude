import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open Cone NormalForms

variable {g : ℕ}

private theorem arithmeticGenusEq_6 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem arithmeticGenusEq_2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : MvPolynomialPolynomialConstBallData R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem arithmeticGenusGt_2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : MvPolynomialPolynomialConstBallData R g}
    (h : C.IsAlgClosedCondition fun _ : Unit => (1 : R)) : (C.map ρ).IsAlgClosedCondition fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [arithmeticGenusEq_2]
  simpa using h L (ρ₀.comp ρ)

private theorem subsemiringDepC (hclImpl : CoeffConditionAlgEquivCondition) {R : Type} [CommRing R] {C C' C'' : MvPolynomialPolynomialConstBallData R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.subsemiringDep C' μ Φ) (h' : C'.subsemiringDep C'' ν Ψ) : C.subsemiringDep C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hclImpl R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem nEq (hclImpl : CoeffConditionAlgEquivCondition) {R : Type} [CommRing R] {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.subsemiringDep C' μ Φ) : C'.subsemiringDep C μ⁻¹ Φ.symm := by
  refine ⟨(((hclImpl R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem subsemiringDepAlgEquiv_2 (hclImpl : CoeffConditionAlgEquivCondition) {R : Type} [CommRing R] {C C' : MvPolynomialPolynomialConstBallData R g}
    (h : C.ring = C'.ring) : C.subsemiringDep C' 1 AlgEquiv.refl :=
  ⟨(hclImpl R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem existsSubsemiringDepUnits (hb : IsAdmissibleCoeffCondition) (hclImpl : CoeffConditionAlgEquivCondition) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.subsemiringDep C' μ Φ) : ∃ Φ', (C.map ρ).subsemiringDep (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((hclImpl R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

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
  have hCells_9 := ((hb O' g D₁ hPowBound_73).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (adjoinLeIffSubsetAdjoinLe hb α hα hD hPowBound_73 hring.ge)
    (adjoinLeIffSubsetAdjoinLe hb α hα hPowBound_73 hD hring.le)
  obtain ⟨b, D', aevalElim_16⟩ := cells.mulEqMapMatrix O' g D₁ hg finsuppSingle_53 hPowBound_73 hexact
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := aevalElim_16
  have h := subsemiringDepC hclImpl (subsemiringDepAlgEquiv_2 hclImpl heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem evalIffIdentity_23 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : DenMinpolyCondition g S₀ Q co cell) {C C' : MvPolynomialPolynomialConstBallData L g} {μ : Lˣ} (hs : C.OrderTacticData μ C') :
    C'.imLmEqReLm co = Q.evalIff (μ : L) (C.imLmEqReLm co) := by
  funext p
  simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, System.evalIff]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem unitsInProof_2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ}
    (hs : C.OrderTacticData μ C') : (C.map ρ).OrderTacticData (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [arithmeticGenusEq_6, arithmeticGenusEq_6, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem mulAssocUnits {R : Type} [CommRing R] {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} (hs : C.OrderTacticData μ C') :
    C'.OrderTacticData μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem isForm_2 (hb : IsAdmissibleCoeffCondition) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : MvPolynomialPolynomialConstBallData R g} {S₀ : Finset ℕ} (h : C.IsFormImpl S₀) : (C.map ρ).IsFormImpl S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [arithmeticGenusEq_6, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem evalIffMemForms (hb : IsAdmissibleCoeffCondition) (hscImpl : ScaleAlgebraMapCondition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : DenMinpolyCondition g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : MvPolynomialPolynomialConstBallData L g} (hC : C.IsFormImpl S₀) (hC' : C'.IsFormImpl S₀) {μ : Lˣ} (hs : C.OrderTacticData μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.formsImpl (C.imLmEqReLm co)) :
    (z.1, Q.evalIff (μ : L) z.2) ∈ Q.formsImpl (C'.imLmEqReLm co) := by
  obtain ⟨b, D, aevalElim_16, hDz⟩ := (hQ.formsImpl L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D aevalElim_16.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (hscImpl L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs aevalElim_16
  refine (hQ.formsImpl L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact evalIffIdentity_23 hQ hDs

private theorem evalIdentity_197 (hb : IsAdmissibleCoeffCondition) (hscImpl : ScaleAlgebraMapCondition) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : DenMinpolyCondition g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : MvPolynomialPolynomialConstBallData E g} (hC : C.IsFormImpl S₀) (hC' : C'.IsFormImpl S₀) {μ : Eˣ} (hs : C.OrderTacticData μ C')
    (h : Q.LowOrbitRangeActionData (C.imLmEqReLm co)) : Q.LowOrbitRangeActionData (C'.imLmEqReLm co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := evalIffMemForms hb hscImpl hg hQ (isForm_2 hb ρ hC') (isForm_2 hb ρ hC)
    (mulAssocUnits (unitsInProof_2 ρ hs)) (z := z) hz
  obtain ⟨z', hz', hzzImpl⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.evalIff (μ : E) z'.2), evalIffMemForms hb hscImpl hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hzzImpl
  refine Prod.ext e1 (funext fun p => ?_)
  have e3Impl := congrFun e2 p
  simp only [System.evalIff, Function.comp_apply, map_mul, map_zpow₀] at e3Impl ⊢
  rw [← e3Impl]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem sumsCells : ArithmeticGenusCondition_31 := by
  intro sumsImpl cells hscImpl _ valuationIdentity_20 g S₀ Q co cell hg hQ F _ _ C S hC hgood E _ _ _ _ hsplit v hvImpl hW
  have hb := cells.rootIff.genusInProof
  have hclImpl := cells.rootIff.genusInProof_2
  have hvu : v ∈ CoversAndRothBounds.aevalEqZero_3 E (Set.univ : Set (FinitePlace F)) := by
    rw [((sumsImpl.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ CoversAndRothBounds.aevalEqZero_3 E {w} := ⟨w, rfl, hw⟩
  have hwS : w ∉ S := fun hwS => hvImpl ⟨w, hwS, hw⟩
  have hcomp := (sumsImpl.2.2.1 F E).2.2 w v hvw
  have hSmallNeFactorialNeZero : small g ≠ 0 := Nat.factorial_ne_zero _
  have hSmallEqHcomp : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.addLtCard.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, hDd, hiso⟩ := hgood w hwS
  have hIsUnitEqBy_13 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, hSmallEqHcomp, inv_one]
    · simp [hSmallNeFactorialNeZero]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, hvalImpl⟩ := valuationIdentity_20 F E w O hO v hvw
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
  have valuationInProof_94 := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have hIsUnitIdentity_12 : IsUnit (small g : O') := by simpa using hIsUnitEqBy_13.map ρ
  obtain ⟨mkSingle, Φ, isHomogeneousTotalDegree_4, hMkSingleCells, hMkSingleCells_2, hSubsemiringDepIdentity_3⟩ := existsIsAdmissibleIsUnit (K' := K') cells hg hIsUnitIdentity_12 valuationInProof_94
  have hMkSingleIdentity_2 : mkSingle.IsAlgClosedCondition fun _ : Unit => (1 : O') :=
    (hscImpl O' g (D.map ρ) mkSingle hg valuationInProof_94).2.1 1 Φ isHomogeneousTotalDegree_4 hSubsemiringDepIdentity_3 (arithmeticGenusGt_2 ρ hDd)
  obtain ⟨Sc, hSc⟩ : mkSingle.cardLeDistBound ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨isHomogeneousTotalDegree_4.card, isHomogeneousTotalDegree_4.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (mkSingle.imLmEqReLm co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' mkSingle Sc hIsUnitIdentity_12 isHomogeneousTotalDegree_4 hMkSingleCells hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with hOneBound_25
    have hic := (hMkSingleIdentity_2 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra hnuImpl
    apply hl
    have hm : MvPolynomial.aeval (mkSingle.imLmEqReLm co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 hnuImpl
    rw [hOneBound_25, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, hCells_13, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have hMulEqSingle : C₁.IsFormImpl S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨hCells_16, ha⟩ := existsSubsemiringDepUnits hb hclImpl κ hC.1 hC₁ hCells_13
  have hMem_2 := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨hHb, hb'⟩ := existsSubsemiringDepUnits hb hclImpl κ hC.1 hMem_2 hiso
  rw [arithmeticGenusEq_2, ← hθ, ← arithmeticGenusEq_2] at hb'
  obtain ⟨codRestrictToSubsemiring, hc⟩ := existsSubsemiringDepUnits hb hclImpl σ valuationInProof_94 isHomogeneousTotalDegree_4 hSubsemiringDepIdentity_3
  have hL := subsemiringDepC hclImpl (subsemiringDepC hclImpl (nEq hclImpl ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have hIsFormIdentity_4 := isForm_2 hb κ hMulEqSingle
  have hIsUnitEqCastNeZero : IsUnit (small g : L) := (Nat.cast_ne_zero.2 hSmallNeFactorialNeZero).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.extensionsInProof_2 L g (C₁.map κ) hg hIsUnitEqCastNeZero hIsFormIdentity_4.1).2 (mkSingle.map σ) _
    ((hb O' g mkSingle isHomogeneousTotalDegree_4).2.2.2.2.2.1 L σ).1 hL (((hb O' g mkSingle isHomogeneousTotalDegree_4).2.2.2.2.2.1 L σ).2.2.1 hMkSingleCells).1
  have hCellEqBy : (C₁.map κ).SmoothMatrixMembershipCondition (cell Sc) bL (mkSingle.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g mkSingle isHomogeneousTotalDegree_4).2.2.2.2.2.1 L σ).2.2.1 hMkSingleCells, ?_⟩
    rw [((hb O' g mkSingle isHomogeneousTotalDegree_4).2.2.2.2.2.1 L σ).2.1]
    exact hMkSingleCells_2.map σ
  have hMkSingleIdentity : (Sc, (mkSingle.map σ).imLmEqReLm co) ∈ Q.formsImpl ((C₁.map κ).imLmEqReLm co) :=
    (hQ.formsImpl L _ hIsFormIdentity_4 _).2 ⟨bL, mkSingle.map σ, hCellEqBy, rfl⟩
  have hCardEqMinIndexCard := evalIdentity_197 hb hscImpl hg hQ (isForm_2 hb (algebraMap F E) hC)
    (isForm_2 hb (algebraMap F E) hMulEqSingle) (unitsInProof_2 (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, hzzImpl⟩ := hCardEqMinIndexCard L ι _ hMkSingleIdentity
  obtain ⟨hz1Impl, hz2⟩ := Prod.mk.inj hzzImpl
  have hAlgebraMapIdentity_43 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (mkSingle.imLmEqReLm co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.evalIff (μ : F) (C.imLmEqReLm co) = C₁.imLmEqReLm co := (evalIffIdentity_23 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((hvalImpl _ _ (hAlgebraMapIdentity_43 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (mkSingle.imLmEqReLm co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have hAlgebraMapEqPowerSeries : ι a = τ (algebraMap O' K' u) := by
      rw [mvPolynomialIdentity_7, ← hz1Impl, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [mvPolynomialIdentity_7]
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

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
