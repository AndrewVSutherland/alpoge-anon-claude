import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.CellsTop

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3

open GenusImpl.MetricBallCondition
open GenusImpl.MetricBallCondition Set Cone GenusImpl
open scoped LaurentSeries

namespace cellFormHeight

theorem ringHomEqC {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk cardLeDistBound f =>
    simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem homogeneousEqP {R : Type} [CommRing R] {g n : ℕ} (M : CellData R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.toMvPolynomialPolynomialConstBallData.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : CellData R g n) = M
  rw [ringHomEqC]
  rfl

theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CellData R g n)
    (ρ : R →+* R') : (M.map ρ).evalIdentity_2 = ρ ∘ M.evalIdentity_2 := by
  funext p
  cases p <;> rfl

theorem isForm_10 (cells : GenusImpl.NormalForms.TopIntSmulSubData) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : MvPolynomialPolynomialConstBallData K g) (hC : C.IsFormImpl S₀) (ρ : K →+* R') : (C.map ρ).IsFormImpl S₀ := by
  have hm := ((cells.rootIff.genusInProof K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem isUnitSmall {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem isForm_2 (aevalEqZero_7 : RestrictIsOpenBaseSecData) (cellsInProof_12 : IsUnitSmallCondition_3) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : CellData K g n)
    (hM : M.IsFormImpl S₀) (ρ : K →+* R') : (M.map ρ).IsFormImpl S₀ :=
  ⟨isForm_10 aevalEqZero_7.cells M.toMvPolynomialPolynomialConstBallData hM.1 ρ, (cellsInProof_12 g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem nEq (cells : GenusImpl.NormalForms.TopIntSmulSubData) {K : Type} [Field K] {g : ℕ} (C D : MvPolynomialPolynomialConstBallData K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.subsemiringDep D 1 Φ) : D.subsemiringDep C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.rootIff.genusInProof_2 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem subsemiringDepAlgEquiv {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) : C.subsemiringDep C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem hahnSeriesSingle (aevalEqZero_7 : RestrictIsOpenBaseSecData) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : CellData K g n) (hM : M.IsFormImpl S₀) : M.SmoothMatrixMembershipCondition M.cardLeDistBound 0 M := by
  have hfnImpl : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.instMulIdentityCard (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, MvPolynomialPolynomialConstBallData.instMulIdentityCard, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, subsemiringDepAlgEquiv M.toMvPolynomialPolynomialConstBallData, hfnImpl⟩, hM.1.2.2.1,
    (aevalEqZero_7.cells.normalForm K g M.toMvPolynomialPolynomialConstBallData hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨subsemiringDepAlgEquiv M.toMvPolynomialPolynomialConstBallData, fun i j => ?_⟩, hfnImpl⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((aevalEqZero_7.freeRingFilterCondition K g M.toMvPolynomialPolynomialConstBallData hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end cellFormHeight

theorem cellFormHeight : ArithmeticGeneratorsCondition_30 := by
  intro aevalEqZero_7 cellsInProof_12 g n S₀ Q co cell hg wittVector_117 K _ _ r M M' formHeightImpl hP toBlocksInProof_2
  have hsK : IsUnit (small g : K) := cellFormHeight.isUnitSmall g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.evalIdentity_2 ∘ co) = (M.map ρ).evalIdentity_2 ∘ co := by
      rw [cellFormHeight.evalIdentityIdentity_4, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (wittVector_117.formsImpl L' (M.map ρ)
      (cellFormHeight.isForm_2 aevalEqZero_7 cellsInProof_12 hg hsK M formHeightImpl ρ) z).1 hz
    obtain ⟨a, ha⟩ := toBlocksInProof_2.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := toBlocksInProof_2.1 a
    have hMatrixBound : (M' a).cardLeDistBound = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).evalIdentity_2 ∘ co), ?_, ?_⟩
    · refine (wittVector_117.formsImpl K M formHeightImpl _).2 ⟨b', M' a, ?_, rfl⟩
      show M.SmoothMatrixMembershipCondition (cell z.1) b' (M' a)
      rw [← hMatrixBound]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).evalIdentity_2 ∘ co)
      rw [← hD, cellFormHeight.evalIdentityIdentity_4, Function.comp_assoc]
  · obtain ⟨a, -⟩ := toBlocksInProof_2.2 K (RingHom.id K) M.cardLeDistBound 0 M (by
      rw [cellFormHeight.homogeneousEqP]
      exact cellFormHeight.hahnSeriesSingle aevalEqZero_7 hg hsK M formHeightImpl)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (wittVector_117.formsImpl K M formHeightImpl z).1 hz
      obtain ⟨a, ha⟩ := toBlocksInProof_2.2 K (RingHom.id K) (cell z.1) b D
        (by rw [cellFormHeight.homogeneousEqP]; exact hS)
      exact ⟨a, by rw [← hD, ha, cellFormHeight.homogeneousEqP]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := toBlocksInProof_2.1 a
      have hcell : CardCondition_8 g (M' a).cardLeDistBound := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).cardLeDistBound ∈ Set.range cell := by
        rw [wittVector_117.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).evalIdentity_2 ∘ co), (wittVector_117.formsImpl K M formHeightImpl _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.SmoothMatrixMembershipCondition (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, hIso, -⟩, hN, -⟩, -, -⟩ := toBlocksInProof_2.1 a
    have hne' : ∀ p ∈ GenusImpl.icc_3 g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      hNeInProof (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have hNotInPrimeEqCells : (M' a).toMvPolynomialPolynomialConstBallData.notInPrime :=
      (aevalEqZero_7.cells.constantInProof K g (M' a).toMvPolynomialPolynomialConstBallData hg hVc).2.1 hsK.ne_zero hN hne'
    have hBad : M.toMvPolynomialPolynomialConstBallData.notInPrime := (aevalEqZero_7.cells.constantInProof K g (M' a).toMvPolynomialPolynomialConstBallData hg hVc).2.2.1 M.toMvPolynomialPolynomialConstBallData
      _ _ (cellFormHeight.nEq aevalEqZero_7.cells M.toMvPolynomialPolynomialConstBallData (M' a).toMvPolynomialPolynomialConstBallData Φ hIso) hNotInPrimeEqCells
    let ι := algebraMap K (AlgebraicClosure K)
    have hNotInPrimeEqCells_2 : (M.map ι).toMvPolynomialPolynomialConstBallData.notInPrime :=
      (aevalEqZero_7.cells.constantInProof K g M.toMvPolynomialPolynomialConstBallData hg formHeightImpl.1.1).2.2.2 _ ι hBad
    have hCellsCellIdentity := cellFormHeight.isForm_2 aevalEqZero_7 cellsInProof_12 hg hsK M formHeightImpl ι
    have hnot := (aevalEqZero_7.cells.constantInProof _ g (M.map ι).toMvPolynomialPolynomialConstBallData hg hCellsCellIdentity.1.1).1 hNotInPrimeEqCells_2
    have hOrderDistinct : (M.map ι).cardLeDistBound = cell Q.base := by
      rw [wittVector_117.cells.1]
      exact hCellsCellIdentity.1.2.2.2
    have hdisc := wittVector_117.discr (AlgebraicClosure K) (M.map ι) Q.base
      (cellFormHeight.isUnitSmall g) hCellsCellIdentity.2 hCellsCellIdentity.1.2.2.1 hOrderDistinct
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).evalIdentity_2 ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [cellFormHeight.evalIdentityIdentity_4, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [cellFormHeight.homogeneousEqP] at hic
    exact hnot hic.1

end Arithmetic.MilnorWood.MarkedCurves.SubmoduleMvPolynomialCondition_3
