module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint
public import P.EllipticGaloisImages.WeierstrassPFunction.AffineEquationIffNonsingularOf
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeDivTwoNotMemLattice
public import P.EllipticGaloisImages.WeierstrassPFunction.WeierstrassPSubNeZero
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticePeriodPair
public import P.EllipticGaloisImages.WeierstrassPFunction.HderivHP
public import P.EllipticGaloisImages.WeierstrassPFunction.DifferentiableOnDerivWeierstrass
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeZeroMem

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma latticeCountable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def latticeInProof_12 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma latticeCountable_3 (L : PeriodPair) (z : ℂ) :
    (latticeInProof_12 L z).Countable :=
  (latticeCountable L).union (((latticeCountable L).preimage (add_right_injective z)).union
    ((latticeCountable L).preimage sub_right_injective))

private lemma hderivHP_5 (hF : PeriodPairLatticeCondition) : WeierstrassCurvePeriodPairCondition_17 :=
  weierstrassPSubNeZero (latticePeriodPair hF differentiableOnDerivWeierstrass latticeZeroMem)
    (hderivHP_2 differentiableOnDerivWeierstrass
      (latticePeriodPair hF differentiableOnDerivWeierstrass latticeZeroMem))

private lemma valueEqZero_506 {z : ℂ} (hz : z ∈ L.lattice) : toAffinePoint_3 W L z = 0 := by
  simp [toAffinePoint_3, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z))
include hW

private lemma corollariesEq_11 {z : ℂ} (hz : z ∉ L.lattice) :
    toAffinePoint_3 W L z = .some _ _ (hW z hz) := by
  simp [toAffinePoint_3, hz, hW z hz]

private lemma addIdentity_595 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    toAffinePoint_3 W L (z + l) = toAffinePoint_3 W L z := by
  have hX : weierstrassPInProof W L (z + l) = weierstrassPInProof W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : derivWeierstrassPWeierstrassP W L (z + l) = derivWeierstrassPWeierstrassP W L z := by
    unfold derivWeierstrassPWeierstrassP
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * weierstrassPInProof W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [valueEqZero_506 hz, valueEqZero_506 (add_mem hz hl)]
  · have hzlImpl : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [corollariesEq_11 hW hz, corollariesEq_11 hW hzlImpl]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma addIdentity_728 (hF : PeriodPairLatticeCondition) (z : ℂ) {t : ℂ}
    (ht : t ∉ latticeInProof_12 L z) :
    toAffinePoint_3 W L (z + t) = toAffinePoint_3 W L z + toAffinePoint_3 W L t := by
  simp only [latticeInProof_12, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, addIdentity_595 hW t hz, valueEqZero_506 hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : weierstrassPInProof W L z ≠ weierstrassPInProof W L t := fun h ↦ hP (by simpa [weierstrassPInProof] using h)
  obtain ⟨hx, hy⟩ := hderivHP_5 hF W L z t hz ht hP
  rw [corollariesEq_11 hW hs, corollariesEq_11 hW hz, corollariesEq_11 hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma addIdentity_787 (hF : PeriodPairLatticeCondition) (z w : ℂ) :
    toAffinePoint_3 W L (z + w) = toAffinePoint_3 W L z + toAffinePoint_3 W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (latticeInProof_12 L (z + w) ∪ latticeInProof_12 L w ∪
      (w + ·) ⁻¹' latticeInProof_12 L z)ᶜ :=
    ((((latticeCountable_3 L _).union (latticeCountable_3 L w)).union
      ((latticeCountable_3 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := addIdentity_728 hW hF z ht.2
  rw [← add_assoc, addIdentity_728 hW hF _ ht.1.1,
    addIdentity_728 hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma latticeToAffine (hF : PeriodPairLatticeCondition) (hL : CorollariesCondition_2 W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z) :=
  (affineEquationIffNonsingularOf hF (latticeDivTwoNotMemLattice hF) W L hL).1

theorem latticeIff_2 (hF : PeriodPairLatticeCondition) (hL : CorollariesCondition_2 W L) (z : ℂ) :
    toAffinePoint_3 W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, valueEqZero_506⟩
  by_contra hz
  rw [corollariesEq_11 (latticeToAffine hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem existsToAffineNonsingular_2 (hF : PeriodPairLatticeCondition) (hL : CorollariesCondition_2 W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z),
      toAffinePoint_3 W L z = .some _ _ h :=
  ⟨_, corollariesEq_11 (latticeToAffine hF hL) hz⟩

theorem addIdentity_42 (hF : PeriodPairLatticeCondition) (hL : CorollariesCondition_2 W L) (z w : ℂ) :
    toAffinePoint_3 W L (z + w) = toAffinePoint_3 W L z + toAffinePoint_3 W L w :=
  addIdentity_787 (latticeToAffine hF hL) hF z w

theorem surjectiveInProof_3 (hF : PeriodPairLatticeCondition) (hL : CorollariesCondition_2 W L) :
    Function.Surjective (toAffinePoint_3 W L) := by
  obtain ⟨hW, hsurj⟩ := affineEquationIffNonsingularOf hF (latticeDivTwoNotMemLattice hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, valueEqZero_506 L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [corollariesEq_11 hW hz]
    subst hx hy
    rfl

noncomputable def toAffinePoint_13 (hF : PeriodPairLatticeCondition) (hL : CorollariesCondition_2 W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (toAffinePoint_3 W L) (addIdentity_42 hF hL)

end Corollaries
