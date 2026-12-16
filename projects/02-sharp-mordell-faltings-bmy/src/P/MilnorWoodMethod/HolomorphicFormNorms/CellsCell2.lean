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

namespace cellsCell_4

theorem homogeneousEqP {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk cardLeDistBound f =>
    simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem arithmeticGenusEq_4 {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : MvPolynomialPolynomialConstBallData R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).imLmEqReLm co = ρ ∘ C.imLmEqReLm co :=
  rfl

theorem isForm_2 (cells : TopIntSmulSubData) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : MvPolynomialPolynomialConstBallData K g) (hC : C.IsFormImpl S₀) (ρ : K →+* R') : (C.map ρ).IsFormImpl S₀ := by
  have hm := ((cells.rootIff.genusInProof K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem isUnitSmall {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem nEq (cells : TopIntSmulSubData) {K : Type} [Field K] {g : ℕ} (C D : MvPolynomialPolynomialConstBallData K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.subsemiringDep D 1 Φ) : D.subsemiringDep C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.rootIff.genusInProof_2 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end cellsCell_4

theorem cellsCell_4 : GroundValConditionCondition := by
  intro cells cellsCell_5 g S₀ Q co cell hg wittVector_117 K _ _ r C C' formHeightImpl hP toBlocksInProof_2
  have hsK : IsUnit (small g : K) := cellsCell_4.isUnitSmall g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← cellsCell_4.arithmeticGenusEq_4] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (wittVector_117.formsImpl L' (C.map ρ) (cellsCell_4.isForm_2 cells C formHeightImpl ρ) z).1 hz
    obtain ⟨a, ha⟩ := toBlocksInProof_2.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := toBlocksInProof_2.1 a
    have hMatrixBound : (C' a).cardLeDistBound = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).imLmEqReLm co), ?_, ?_⟩
    · refine (wittVector_117.formsImpl K C formHeightImpl _).2 ⟨b', C' a, ?_, rfl⟩
      show C.SmoothMatrixMembershipCondition (cell z.1) b' (C' a)
      rw [← hMatrixBound]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).imLmEqReLm co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK formHeightImpl.1 formHeightImpl.2.1).2.1
    obtain ⟨a, -⟩ := toBlocksInProof_2.2 K (RingHom.id K) C.cardLeDistBound b D (by rw [cellsCell_4.homogeneousEqP]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (wittVector_117.formsImpl K C formHeightImpl z).1 hz
      obtain ⟨a, ha⟩ := toBlocksInProof_2.2 K (RingHom.id K) (cell z.1) b D (by rw [cellsCell_4.homogeneousEqP]; exact hS)
      exact ⟨a, by rw [← hD, ha, cellsCell_4.homogeneousEqP]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := toBlocksInProof_2.1 a
      have hcell : CardCondition_8 g (C' a).cardLeDistBound := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).cardLeDistBound ∈ Set.range cell := by
        rw [wittVector_117.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).imLmEqReLm co), (wittVector_117.formsImpl K C formHeightImpl _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.SmoothMatrixMembershipCondition (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨b, hSt, hN, -⟩ := toBlocksInProof_2.1 a
    obtain ⟨-, hV', -, Φ, hIso, -⟩ := hSt
    have hNotInPrimeEqCells : (C' a).notInPrime := (cells.constantInProof K g (C' a) hg hV').2.1 hsK.ne_zero hN hNeInProof
    have hBad : C.notInPrime := (cells.constantInProof K g (C' a) hg hV').2.2.1 C _ _
      (cellsCell_4.nEq cells C (C' a) Φ hIso) hNotInPrimeEqCells
    let ι := algebraMap K (AlgebraicClosure K)
    have hNotInPrimeEqCells_2 : (C.map ι).notInPrime := (cells.constantInProof K g C hg formHeightImpl.1).2.2.2 _ ι hBad
    have hCellsCellIdentity := cellsCell_4.isForm_2 cells C formHeightImpl ι
    have hnot := (cells.constantInProof _ g (C.map ι) hg hCellsCellIdentity.1).1 hNotInPrimeEqCells_2
    have hOrderDistinct : (C.map ι).cardLeDistBound = cell Q.base := by
      rw [wittVector_117.cells.1]
      exact hCellsCellIdentity.2.2.2
    have hdisc := wittVector_117.discr (AlgebraicClosure K) (C.map ι) Q.base
      (cellsCell_4.isUnitSmall g) hCellsCellIdentity.1 hCellsCellIdentity.2.2.1 hOrderDistinct
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.imLmEqReLm co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [cellsCell_4.homogeneousEqP] at hic
    exact hnot hic

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
