import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.CellHeightBounds.CIdentity

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable

open Arithmetic.MilnorWood.GenusImpl (MvPolynomialPolynomialConstBallData small)

variable {g n : ℕ}

private theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : CellData R g n) :
    (M.map ρ).evalIdentity_2 = ρ ∘ M.evalIdentity_2 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem mIdentity_46 {R : Type} [CommRing R] {M M' : CellData R g n} (h₁ : M.toMvPolynomialPolynomialConstBallData = M'.toMvPolynomialPolynomialConstBallData)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem aevalIdentity_27 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem valueEqAlgebraMap {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : valueImpl (ρ ∘ p) (y.map ρ) = ρ (valueImpl p y) := by
  unfold valueImpl
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem isPoint_3 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : MvPolynomialPolynomialConstBallData R g} {p : ℕ → R} (h : IsPointInProof (C.map ρ) (ρ ∘ p)) : IsPointInProof C p := by
  obtain ⟨h0, hMatrixBound, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact hMatrixBound j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← valueEqAlgebraMap hρ, hm]
  exact hmul a b

private theorem rangeIccInProof_2 {N : ℕ} {co : Fin N → CardCarrier n} (h : Set.range co = rangeIccInProof g n)
    {P : CardCarrier n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ rangeIccInProof g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem inlMemRangeIcc {p : ℕ × ℤ} (hp : p ∈ GenusImpl.rangeIccInProof g) : (Sum.inl p : CardCarrier n) ∈ rangeIccInProof g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem inrMemRangeIcc (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : CardCarrier n) ∈ rangeIccInProof g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem isAlgClosedIff {R : Type} [CommRing R] {M : CellData R g n} {ι : Type} {δ : ι → R}
    (h : M.IsAlgClosedCondition δ) : (M.IsAlgClosedCondition fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem iffAlgebraicClosureAlgebraMap {L : Type} [Field L] {M : CellData L g n} {ι : Type} {δ : ι → L}
    (h : M.IsAlgClosedCondition δ) : (M.IsAlgClosedCondition fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [isAlgClosedIff h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem isUnitIff_8 {O : Type} [CommRing O] [IsLocalRing O] {M : CellData O g n} {ι : Type}
    {δ : ι → O} (h : M.IsAlgClosedCondition δ) : (M.IsAlgClosedCondition fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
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

private theorem mIdentity_64 (cells : GenusImpl.NormalForms.TopIntSmulSubData) (freeRingFilterCondition : MetricDistPData) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : CellData L g n} (hM : M.IsAdmissibleImpl) (hM' : M'.IsAdmissibleImpl) (hN : M.SubMatrixLowRelEqCases) (hN' : M'.SubMatrixLowRelEqCases)
    (hOrderDistinct : M.cardLeDistBound = M'.cardLeDistBound) (prodMulDistribHprod : ∀ p ∈ rangeIccInProof g n, M.evalIdentity_2 p = M'.evalIdentity_2 p) : M = M' := by
  have hc : M.toMvPolynomialPolynomialConstBallData = M'.toMvPolynomialPolynomialConstBallData :=
    GenusImpl.CellHeightBounds.CoeffTruncLTOfLeCoeffTruncLTOfLtTheory.cIdentity_11 cells.rootIff.genusInProof cells.rootIff.relation hg hM.1 hM'.1 hN hN'
      hOrderDistinct fun p hp => prodMulDistribHprod (Sum.inl p) (inlMemRangeIcc hp)
  refine mIdentity_46 hc (funext fun i => ?_)
  obtain ⟨-, hpts⟩ := freeRingFilterCondition L g M.toMvPolynomialPolynomialConstBallData hM.1
  have hp' : IsPointInProof M.toMvPolynomialPolynomialConstBallData (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((hpts (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (prodMulDistribHprod (Sum.inr (i, j)) (inrMemRangeIcc i hj)).symm).symm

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

private theorem cellsRootIff_2 (cells : GenusImpl.NormalForms.TopIntSmulSubData) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : MvPolynomialPolynomialConstBallData R g} (hs : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : MvPolynomialPolynomialConstBallData R g} (h : C.SmoothMatrixMembershipCondition S b D) : (C.map ρ).SmoothMatrixMembershipCondition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, hmapImpl, -⟩ := cells.rootIff.genusInProof R g D hst.2.1
  refine ⟨((cells.extensionsInProof_2 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (hmapImpl R' ρ).2.2.1 hN, ?_⟩
  rw [(hmapImpl R' ρ).2.1]
  exact hj.map ρ

private theorem cellsAlgebraicClosure (cells : GenusImpl.NormalForms.TopIntSmulSubData) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : MvPolynomialPolynomialConstBallData L g} (hC : C.IsAdmissibleImpl) : {D : MvPolynomialPolynomialConstBallData L g | ∃ S b, C.SmoothMatrixMembershipCondition S b D}.Finite := by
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

private theorem ofFiniteImageCells (cells : GenusImpl.NormalForms.TopIntSmulSubData) (freeRingFilterCondition : MetricDistPData) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : CellData L g n} (hM : M.IsAdmissibleImpl) :
    {D : CellData L g n | ∃ S b, M.SmoothMatrixMembershipCondition S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := CellData.toMvPolynomialPolynomialConstBallData) ((cellsAlgebraicClosure cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have hSubsemiringDepEqBy : M.toMvPolynomialPolynomialConstBallData.subsemiringDep D₁.toMvPolynomialPolynomialConstBallData 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.genusInProof_3 L g M.toMvPolynomialPolynomialConstBallData 1 hM.1).1 D₁.toMvPolynomialPolynomialConstBallData Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 hSubsemiringDepEqBy
    subst hΦ
    refine mIdentity_46 hc (funext fun i => ?_)
    obtain ⟨-, hpts⟩ := freeRingFilterCondition L g M.toMvPolynomialPolynomialConstBallData hM.1
    have hp₂ : IsPointInProof D₁.toMvPolynomialPolynomialConstBallData (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((hpts (M.val i) (hM.2 i)).2.2.2.2.2 D₁.toMvPolynomialPolynomialConstBallData 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem existsCharZeroCharZeroOfInjective_2 (cells : GenusImpl.NormalForms.TopIntSmulSubData) (freeRingFilterCondition : MetricDistPData) (tableInProof : IsAdmissibleSubsemiringDepCondition)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → CardCarrier n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : DenMinpolyCondition g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : CellData L g n} (hM : M.IsFormImpl S₀)
    (hspImpl : Q.LowOrbitRangeActionData (M.evalIdentity_2 ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : CellData L' g n} (h : (M.map ρ).SmoothMatrixMembershipCondition S b D) :
    ∃ D' : CellData L g n, (∃ S' b', M.SmoothMatrixMembershipCondition S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, hWittVectorEqToRingHom, -⟩ := cells.rootIff.genusInProof L g M.toMvPolynomialPolynomialConstBallData hM.1.1
  have hLamEqBy_12 : (M.map ρ).IsFormImpl S₀ :=
    ⟨⟨(hWittVectorEqToRingHom L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (hWittVectorEqToRingHom L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((tableInProof L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have hDv : D.IsAdmissibleImpl := h.2.1
  have hCastSuccIdentity : D.cardLeDistBound = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨hCastSuccIdentity ▸ hDv.1.card, fun i hi => hDv.1.range i (hCastSuccIdentity ▸ hi)⟩
  have hz : (S', D.evalIdentity_2 ∘ co) ∈ Q.formsImpl ((M.map ρ).evalIdentity_2 ∘ co) :=
    (hD.formsImpl L' (M.map ρ) hLamEqBy_12 (S', D.evalIdentity_2 ∘ co)).2
      ⟨b, D, show (M.map ρ).SmoothMatrixMembershipCondition (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [evalIdentityIdentity_4] at hz
  obtain ⟨z', hz', hzzImpl⟩ := hspImpl L' ρ _ hz
  obtain ⟨b', D', aevalElim_16, hcoImpl⟩ := (hD.formsImpl L M hM z').1 hz'
  refine ⟨D', ⟨_, b', aevalElim_16⟩, ?_⟩
  obtain ⟨-, -, -, -, -, hUnitIdentity, -⟩ := cells.rootIff.genusInProof L g D'.toMvPolynomialPolynomialConstBallData aevalElim_16.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst hzzImpl
  have h2 : D.evalIdentity_2 ∘ co = ρ ∘ z'.2 := congrArg Prod.snd hzzImpl
  refine mIdentity_64 cells freeRingFilterCondition hg hDv ((tableInProof L g n D' hg aevalElim_16.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((hUnitIdentity L' ρ).2.2.1 aevalElim_16.1.2.1) ?_ ?_
  · show D.cardLeDistBound = D'.cardLeDistBound
    rw [hCastSuccIdentity, ← hS', h1]
    exact aevalElim_16.1.1.2.2.1.symm
  · refine rangeIccInProof_2 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← hcoImpl] at this
    rw [evalIdentityIdentity_4]
    exact this

theorem coreCell_2 : ArithmeticGeneratorsCondition_19 := by
  intro coreInProof_3 freeRingFilterCondition tableInProof g n S₀ Q co cell hg hD L _ _
  have cells := coreInProof_3.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.rootIff.genusInProof
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' hOrderDistinct hcoImpl => ?_,
    fun O D S hSMemO hDv hDN hOrderDistinct hcoImpl => ?_⟩
  · have hx := (hD.point L (M.evalIdentity_2 ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.IsAlgClosedCondition fun _ : Unit => (1 : L)
    rw [iffAlgebraicClosureAlgebraMap hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T hsTImpl cellsInProof_30
    have hNormLeX := rangeIccInProof_2 (P := fun p => M.evalIdentity_2 p ∈ T) hD.box.1 cellsInProof_30
    have hallImpl := (cells.rootIff.generate L T g M.toMvPolynomialPolynomialConstBallData hg hsTImpl hM.1.1).2 hM.1.2.2.1
      fun p hp => hNormLeX _ (inlMemRangeIcc hp)
    have hvalImpl : ∀ i j, M.val i j ∈ T := fun i =>
      ((freeRingFilterCondition L g M.toMvPolynomialPolynomialConstBallData hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T hallImpl fun j hj => hNormLeX _ (inrMemRangeIcc i hj)
    obtain ⟨C₀, hvImpl, hmapImpl, hN, hE⟩ :=
      (hbl L g M.toMvPolynomialPolynomialConstBallData hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, hallImpl j w⟩, rfl⟩
    let M₀ : CellData T g n := ⟨C₀, fun i j => ⟨M.val i j, hvalImpl i j⟩⟩
    have hSubtypeIdentity_25 : M₀.map T.subtype = M := mIdentity_46 hmapImpl rfl
    refine ⟨M₀, ⟨⟨hvImpl, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, hvImpl, fun i => isPoint_3 (ρ := T.subtype) Subtype.val_injective ?_⟩, hSubtypeIdentity_25⟩
    · rw [← hM.1.2.2.2, ← hmapImpl]
      rfl
    · rw [hmapImpl]
      exact hM.2.2 i
  · intro hspImpl
    have hfin := ofFiniteImageCells cells freeRingFilterCondition hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, aevalElim_16⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, aevalElim_16.1.1.2.2.1 ▸ aevalElim_16⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := existsCharZeroCharZeroOfInjective_2 cells freeRingFilterCondition tableInProof hg hD hM hspImpl ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact mIdentity_64 cells freeRingFilterCondition hg hM hM' hN hN' hOrderDistinct
      (rangeIccInProof_2 hD.box.1 fun i => congrFun hcoImpl i)
  · have hNormLeX := rangeIccInProof_2 (P := fun p => D.evalIdentity_2 p ∈ O) hD.box.1 hcoImpl
    have hallImpl := (cells.rootIff.generate L O.toSubring g D.toMvPolynomialPolynomialConstBallData hg hSMemO hDv.1).2 hDN
      fun p hp => hNormLeX _ (inlMemRangeIcc hp)
    have hvalImpl : ∀ i j, D.val i j ∈ O := fun i =>
      ((freeRingFilterCondition L g D.toMvPolynomialPolynomialConstBallData hDv.1).2 (D.val i) (hDv.2 i)).2.2.2.1 O.toSubring hallImpl
        fun j hj => hNormLeX _ (inrMemRangeIcc i hj)
    obtain ⟨D₀, hvImpl, hmapImpl, hN, -⟩ :=
      (hbl L g D.toMvPolynomialPolynomialConstBallData hDv.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, hallImpl j w⟩, rfl⟩
    let D₁ : CellData O g n := ⟨D₀, fun i j => ⟨D.val i j, hvalImpl i j⟩⟩
    have hSubtypeIdentity_12 : D₁.map O.subtype = D := mIdentity_46 hmapImpl rfl
    have hv₁ : D₁.IsAdmissibleImpl := ⟨hvImpl, fun i => isPoint_3 (ρ := O.subtype) Subtype.val_injective (by rw [hmapImpl]; exact hDv.2 i)⟩
    refine ⟨D₁, hv₁, hSubtypeIdentity_12, ?_⟩
    have hCellIdentity_9 : D₁.cardLeDistBound = cell S := by rw [← hOrderDistinct, ← hmapImpl]; rfl
    show _ ↔ D₁.IsAlgClosedCondition fun _ : Unit => (1 : O)
    rw [isUnitIff_8 (hD.discr O D₁ S hSMemO hv₁ (hN hDN) hCellIdentity_9)]
    refine exists_congr fun l => ?_
    rw [← hSubtypeIdentity_12, evalIdentityIdentity_4, Function.comp_assoc, aevalIdentity_27, ValuationSubring.valuation_eq_one_iff]
    rfl

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
