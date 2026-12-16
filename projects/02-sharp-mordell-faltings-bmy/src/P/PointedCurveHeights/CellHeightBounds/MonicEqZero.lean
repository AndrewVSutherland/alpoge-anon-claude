import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.GenerateRelationTheory
open NormalForms

theorem coeffCondition_76 {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : CoeffCondition_4 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : CoeffCondition_2 j y) : CoeffCondition_2 j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem mvPolynomialInProof_220 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : MvPolynomialAevalCondition_4 a b y z F) : MvPolynomialAevalCondition_4 a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem coeffMemO_4 (cells : TopIntSmulSubData) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : MvPolynomialPolynomialConstBallData L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.IsAdmissibleImpl) (hN : D'.SubMatrixLowRelEqCases)
    (hdisc : ∀ p ∈ icc_3 g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have fromBlocksIdentity := cells.rootIff.genusInProof L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : SubmoduleLenCondition g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, fromBlocksIdentity.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      CoeffCondition_10 (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w hValuationEqBy_2
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(fromBlocksIdentity.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ icc_3 g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast hValuationEqBy_2⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.rootIff.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem coeffConditionMemSubtype (cells : TopIntSmulSubData) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : MvPolynomialPolynomialConstBallData O g)
    (D' : MvPolynomialPolynomialConstBallData L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.IsAdmissibleImpl) (hiso : (D.map O.subtype).subsemiringDep D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    CoeffCondition_2 j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      CoeffCondition_2 j (Φ.symm (D'.f j)) := by
  have hmono := (cells.rootIff.genusInProof L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : CoeffCondition_4 1 Φ.symm := by
    have := (((cells.rootIff.genusInProof_2 L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, coeffCondition_76 hsymm hmono⟩
  have hmemImpl := hmem
  rw [← hiso.2] at hmemImpl
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp hmemImpl
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem monicEqZero (cells : TopIntSmulSubData) {L : Type} [Field L] {g : ℕ} (D' : MvPolynomialPolynomialConstBallData L g) (hg : 0 < g)
    (hD' : D'.IsAdmissibleImpl) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, MvPolynomialAevalCondition_4 j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      MvPolynomialAevalCondition_4 j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have fromBlocksIdentity := cells.rootIff.genusInProof L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.rootIff.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (fromBlocksIdentity.2.1 j hj) (fromBlocksIdentity.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, mvPolynomialInProof_220 Ψ hF⟩

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.GenerateRelationTheory
