import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open NormalForms

variable {R : Type} [CommRing R] {g : ℕ}

private lemma MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl {C C' C'' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} (h' : C.OrderTacticData μ C')
    (h'' : C.OrderTacticData μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨hAlgebraicIndependentEqBy, hcImpl⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := hcImpl j (n + j)
    simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' hAlgebraicIndependentEqBy
  subst hf
  rw [hg', hAlgebraicIndependentEqBy]

private lemma MvPolynomialPolynomialConstBallData.subsemiringDep.cotGt (cells : TopIntSmulSubData) {C D : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hD : D.IsAdmissibleImpl)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.subsemiringDep D μ Φ) (hd : C.IsAlgClosedCondition fun _ : Unit => (1 : R)) :
    D.IsAlgClosedCondition fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((cells.rootIff.genusInProof_2 R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have hiso' := ((cells.rootIff.genusInProof R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso latticeInProof_18 hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← hiso'.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma MvPolynomialPolynomialConstBallData.hIdentity {R' R'' : Type} [CommRing R'] [CommRing R''] (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma MvPolynomialPolynomialConstBallData.notNotInPrime_2 (cells : TopIntSmulSubData) {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hC : C.IsAdmissibleImpl)
    (hd : C.IsAlgClosedCondition fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).notInPrime := by
  intro hUnivGtGood
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have hvImpl : (C.map ρ).IsAdmissibleImpl := ((cells.rootIff.genusInProof R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).IsAdmissibleImpl :=
    ((cells.rootIff.genusInProof R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have hFinrankLtLog : (C.map (ι.comp ρ)).notInPrime := by
    rw [← MvPolynomialPolynomialConstBallData.hIdentity]
    exact (cells.constantInProof L g (C.map ρ) hg hvImpl).2.2.2 _ ι hUnivGtGood
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.constantInProof _ g _ hg hv').1 hFinrankLtLog hic

private lemma MvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition.evalIff (cells : TopIntSmulSubData) {C D C' D' : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.OrderTacticData μ C') (hD' : D.OrderTacticData μ D')
    (hs : C.SmoothMatrixMembershipCondition S b D) : ∃ b', C'.SmoothMatrixMembershipCondition S b' D' := by
  obtain ⟨⟨hb0Impl, hDv, hDS, Φ, hiso, hfnImpl⟩, hN, hjacImpl⟩ := hs
  obtain ⟨C₁, mvPolynomialPadicAlgCl, -, hC₁, hisoC, coeffInProof_58, -, -, -⟩ := (cells.rootIff.genusInProof R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, hDifferentiableAtEqBy, hCells_14, hPowBound_73, hCells_12, hNatDegreeLeG, hCells_15, transcendentalZMod, -⟩ :=
    (cells.rootIff.genusInProof R g D hDv).2.2.2.2.1 μ
  obtain rfl := MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl hC' hC₁
  obtain rfl := MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl hD' hPowBound_73
  have hframesInProof := cells.rootIff.genusInProof_2 R
  have hsymm := ((hframesInProof.2 μ).2 mvPolynomialPadicAlgCl hisoC.1).1
  have h1 := ((hframesInProof.2 1).2 Φ hiso.1).2.1 μ hDifferentiableAtEqBy hCells_12.1
  have h2 := ((hframesInProof.2 μ⁻¹).2 mvPolynomialPadicAlgCl.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hsmImpl : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • mvPolynomialPadicAlgCl (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, coeffInProof_58, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have starNegNegDotProductEq : C'.instMulIdentityCard (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • mvPolynomialPadicAlgCl (C.instMulIdentityCard b) := by
    simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, hf, map_add, map_sum, hsmImpl, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, hCells_14, ?_, mvPolynomialPadicAlgCl.symm.trans (Φ.trans hDifferentiableAtEqBy), ⟨h2, ?_⟩, ?_⟩, transcendentalZMod hN, ?_⟩⟩
  · simp [hb0Impl h (hC'.1 ▸ hh)]
  · rw [hD'.1, hDS]
  · rw [← hCells_12.2, ← hiso.2, ← hisoC.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [starNegNegDotProductEq, AlgEquiv.trans_apply, AlgEquiv.trans_apply, hsmImpl, AlgEquiv.symm_apply_apply,
      hsmImpl, hfnImpl, hsmImpl]
    ext n
    rw [HahnSeries.coeff_smul, hNatDegreeLeG, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [hCells_15]
    exact hjacImpl

theorem charZeroRingHom : ArithmeticGenusCondition_5 := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => MvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition.evalIff cells hC hC' hD' hs,
    fun _ _ hD hiso hd => MvPolynomialPolynomialConstBallData.subsemiringDep.cotGt cells hC hD hiso hd,
    fun hd L _ ρ => MvPolynomialPolynomialConstBallData.notNotInPrime_2 cells hg hC hd L ρ⟩

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
