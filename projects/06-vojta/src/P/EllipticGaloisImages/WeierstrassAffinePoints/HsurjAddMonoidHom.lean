module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def toAffinePoint_3
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def latticeInProof_12 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma latticeCountable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma latticeCountable_3 (L : PeriodPair) (z : ℂ) :
    (latticeInProof_12 L z).Countable :=
  (latticeCountable L).union (((latticeCountable L).preimage (add_right_injective z)).union
    ((latticeCountable L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (weierstrassPInProof W L z) (derivWeierstrassPWeierstrassP W L z))

private lemma valueEqZero_506 {z : ℂ} (hz : z ∈ L.lattice) : toAffinePoint_3 hW z = 0 := by
  simp [toAffinePoint_3, hz]

private lemma addIdentity_595 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    toAffinePoint_3 hW (z + l) = toAffinePoint_3 hW z := by
  have hX : weierstrassPInProof W L (z + l) = weierstrassPInProof W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : derivWeierstrassPWeierstrassP W L (z + l) = derivWeierstrassPWeierstrassP W L z := by
    unfold derivWeierstrassPWeierstrassP
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * weierstrassPInProof W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [valueEqZero_506 hW hz, valueEqZero_506 hW (add_mem hz hl)]
  · have hzlImpl : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [toAffinePoint_3, hz, hzlImpl, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma addIdentity_42 (hF : PeriodPairLatticeCondition) (pderivInProof_11 : WeierstrassCurvePeriodPairCondition_17) (z : ℂ) {t : ℂ}
    (ht : t ∉ latticeInProof_12 L z) :
    toAffinePoint_3 hW (z + t) = toAffinePoint_3 hW z + toAffinePoint_3 hW t := by
  simp only [latticeInProof_12, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, addIdentity_595 hW t hz, valueEqZero_506 hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : weierstrassPInProof W L z ≠ weierstrassPInProof W L t := fun h ↦ hP (by simpa [weierstrassPInProof] using h)
  obtain ⟨hx, hy⟩ := pderivInProof_11 W L z t hz ht hP
  simp only [toAffinePoint_3, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma addIdentity_812 (hF : PeriodPairLatticeCondition) (pderivInProof_11 : WeierstrassCurvePeriodPairCondition_17) (z w : ℂ) :
    toAffinePoint_3 hW (z + w) = toAffinePoint_3 hW z + toAffinePoint_3 hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (latticeInProof_12 L (z + w) ∪ latticeInProof_12 L w ∪
      (w + ·) ⁻¹' latticeInProof_12 L z)ᶜ :=
    ((((latticeCountable_3 L _).union (latticeCountable_3 L w)).union
      ((latticeCountable_3 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := addIdentity_42 hW hF pderivInProof_11 z ht.2
  rw [← add_assoc, addIdentity_42 hW hF pderivInProof_11 _ ht.1.1, addIdentity_42 hW hF pderivInProof_11 w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem hsurjAddMonoidHom : CorollariesCondition_343 := by
  intro hF hC pderivInProof_11 W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (toAffinePoint_3 hW) (addIdentity_812 hW hF pderivInProof_11), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, valueEqZero_506 hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, toAffinePoint_3, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [valueEqZero_506 hW hz, hz]
    · simp [toAffinePoint_3, hz, Point.some_ne_zero]
  · intro z hz
    simp [toAffinePoint_3, hz, Point.xRep_some, weierstrassPInProof]

end Corollaries
