import P.PointedCurveHeights.CellHeightBounds.MaximalCells
import P.PointedCurveHeights.CellHeightBounds.CIdentity

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds

open Arithmetic.MilnorWood.GenusImpl NormalForms

variable {g : ℕ}

private theorem arithmeticGenusEq_4 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).imLmEqReLm co = ρ ∘ C.imLmEqReLm co :=
  rfl

private theorem hIdentity {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : MvPolynomialPolynomialConstBallData R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show MvPolynomialPolynomialConstBallData.mk _ _ = MvPolynomialPolynomialConstBallData.mk _ _
  congr 1

private theorem injectiveRingHom {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : MvPolynomialPolynomialConstBallData R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨MonotoneCharZeroCondition, subalgebraMatrixGt⟩ := C
  obtain ⟨divisorsImage, mvPolynomialLam⟩ := D
  have hS : MonotoneCharZeroCondition = divisorsImage := congrArg MvPolynomialPolynomialConstBallData.cardLeDistBound h
  have hf : subalgebraMatrixGt = mvPolynomialLam := by
    funext j
    ext n
    exact hρ (congrArg (fun E : MvPolynomialPolynomialConstBallData R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem aevalIdentity_27 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem rangeIccInProof_2 {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = rangeIccInProof g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ rangeIccInProof g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem isAlgClosedIff {R : Type} [CommRing R] {C : MvPolynomialPolynomialConstBallData R g} {ι : Type} {δ : ι → R}
    (h : C.IsAlgClosedCondition δ) : (C.IsAlgClosedCondition fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem iffAlgebraicClosureAlgebraMap {L : Type} [Field L] {C : MvPolynomialPolynomialConstBallData L g} {ι : Type} {δ : ι → L}
    (h : C.IsAlgClosedCondition δ) : (C.IsAlgClosedCondition fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [isAlgClosedIff h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem isUnitIff_8 {O : Type} [CommRing O] [IsLocalRing O] {C : MvPolynomialPolynomialConstBallData O g} {ι : Type}
    {δ : ι → O} (h : C.IsAlgClosedCondition δ) : (C.IsAlgClosedCondition fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [isAlgClosedIff h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure (ResidueField O))
      ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O))
    refine ⟨l, ?_⟩
    by_contra hu
    apply hl
    rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu), map_zero]
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (hl.map ρ).ne_zero⟩

private theorem cellsRootIff_2 (cells : TopIntSmulSubData) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : MvPolynomialPolynomialConstBallData R g} (hs : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : MvPolynomialPolynomialConstBallData R g} (h : C.SmoothMatrixMembershipCondition S b D) : (C.map ρ).SmoothMatrixMembershipCondition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, hmapImpl, -⟩ := cells.rootIff.genusInProof R g D hst.2.1
  refine ⟨((cells.extensionsInProof_2 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (hmapImpl R' ρ).2.2.1 hN, ?_⟩
  rw [(hmapImpl R' ρ).2.1]
  exact hj.map ρ

private theorem cellsAlgebraicClosure (cells : TopIntSmulSubData) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl) : {D : MvPolynomialPolynomialConstBallData L g | ∃ S b, C.SmoothMatrixMembershipCondition S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.extensionsInProof_6 L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', hslImpl⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => injectiveRingHom (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := cellsRootIff_2 cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [hIdentity]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := hslImpl.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem existsCharZeroCharZeroOfInjective_2 (cells : TopIntSmulSubData) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : DenMinpolyCondition g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsFormImpl S₀) (hspImpl : Q.LowOrbitRangeActionData (C.imLmEqReLm co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : MvPolynomialPolynomialConstBallData L' g} (h : (C.map ρ).SmoothMatrixMembershipCondition S b D) :
    ∃ D' : MvPolynomialPolynomialConstBallData L g, (∃ S' b', C.SmoothMatrixMembershipCondition S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, hWittVectorEqToRingHom, -⟩ := cells.rootIff.genusInProof L g C hC.1
  have hMulEqMulLeMulOfNonnegRight_9 : (C.map ρ).IsFormImpl S₀ :=
    ⟨(hWittVectorEqToRingHom L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (hWittVectorEqToRingHom L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have hDv : D.IsAdmissibleImpl := h.1.2.1
  have hCastSuccIdentity : D.cardLeDistBound = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨hCastSuccIdentity ▸ hDv.card, fun i hi => hDv.range i (hCastSuccIdentity ▸ hi)⟩
  have hz : (S', D.imLmEqReLm co) ∈ Q.formsImpl ((C.map ρ).imLmEqReLm co) :=
    (hD.formsImpl L' (C.map ρ) hMulEqMulLeMulOfNonnegRight_9 (S', D.imLmEqReLm co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [arithmeticGenusEq_4] at hz
  obtain ⟨z', hz', hzzImpl⟩ := hspImpl L' ρ _ hz
  obtain ⟨b', D', aevalElim_16, hcoImpl⟩ := (hD.formsImpl L C hC z').1 hz'
  refine ⟨D', ⟨_, b', aevalElim_16⟩, ?_⟩
  obtain ⟨-, -, -, -, -, hUnitIdentity, -⟩ := cells.rootIff.genusInProof L g D' aevalElim_16.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst hzzImpl
  have h2 : D.imLmEqReLm co = ρ ∘ z'.2 := congrArg Prod.snd hzzImpl
  refine CoeffTruncLTOfLeCoeffTruncLTOfLtTheory.cIdentity_11 cells.rootIff.genusInProof cells.rootIff.relation hg hDv (hUnitIdentity L' ρ).1 h.2.1 ((hUnitIdentity L' ρ).2.2.1 aevalElim_16.2.1) ?_ ?_
  · rw [hCastSuccIdentity, ← hS', h1]
    exact aevalElim_16.1.2.2.1.symm
  · refine rangeIccInProof_2 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← hcoImpl] at this
    exact this

theorem cellsCell_3 : ArithmeticCondition_53 := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.rootIff.genusInProof
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' hOrderDistinct hcoImpl => ?_,
    fun O D S hSMemO hDv hDN hOrderDistinct hcoImpl => ?_⟩
  · have hx := (hD.point L (C.imLmEqReLm co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [iffAlgebraicClosureAlgebraMap hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T hsTImpl cellsInProof_30
    have hallImpl := (cells.rootIff.generate L T g C hg hsTImpl hC.1).2 hC.2.2.1
      (rangeIccInProof_2 hD.box.1 cellsInProof_30)
    obtain ⟨C₀, hvImpl, hmapImpl, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, hallImpl j w⟩, rfl⟩
    refine ⟨C₀, ⟨hvImpl, hE hC.2.1, hN hC.2.2.1, ?_⟩, hmapImpl⟩
    rw [← hC.2.2.2, ← hmapImpl]
    rfl
  · intro hspImpl
    have hfin := cellsAlgebraicClosure cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, aevalElim_16⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, aevalElim_16.1.2.2.1 ▸ aevalElim_16⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := existsCharZeroCharZeroOfInjective_2 cells hg hD hC hspImpl ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact CoeffTruncLTOfLeCoeffTruncLTOfLtTheory.cIdentity_11 cells.rootIff.genusInProof cells.rootIff.relation hg hC hC' hN hN' hOrderDistinct (rangeIccInProof_2 hD.box.1 fun i => congrFun hcoImpl i)
  · have hallImpl := (cells.rootIff.generate L O.toSubring g D hg hSMemO hDv).2 hDN (rangeIccInProof_2 hD.box.1 hcoImpl)
    obtain ⟨D₀, hvImpl, hmapImpl, hN, -⟩ :=
      (hbl L g D hDv).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, hallImpl j w⟩, rfl⟩
    refine ⟨D₀, hvImpl, hmapImpl, ?_⟩
    have hCellIdentity_10 : D₀.cardLeDistBound = cell S := by rw [← hOrderDistinct, ← hmapImpl]; rfl
    rw [isUnitIff_8 (hD.discr O D₀ S hSMemO hvImpl (hN hDN) hCellIdentity_10)]
    refine exists_congr fun l => ?_
    rw [← hmapImpl, arithmeticGenusEq_4, aevalIdentity_27, ValuationSubring.valuation_eq_one_iff]
    rfl

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
