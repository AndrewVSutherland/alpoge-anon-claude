import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

private theorem arithmeticGenusEq_2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g)
    (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show MvPolynomialPolynomialConstBallData.mk _ _ = MvPolynomialPolynomialConstBallData.mk _ _
  congr 1

private theorem isUnitSmall_2 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (ρ : R →+* R')
    (h : IsUnit (small g : R)) : IsUnit (small g : R') := by
  simpa using h.map ρ

private theorem rangeMembership_47 {R : Type} [CommRing R] {g : ℕ} {D : MvPolynomialPolynomialConstBallData R g} (hD : D.IsAdmissibleImpl) :
    D.cardLeDistBound ∈ (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) := by
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun i hi => Finset.mem_range.2 (hD.range i hi).2, hD.card⟩

theorem isAdmissibleGenus : OrderOneCentersIsolatedCondition_3 := by
  classical
  intro matInProof_7 hSLImpl hunitInProof_4 dualNumber_36 hIso R K _ _ _ _ _ g C hg finsuppSingle_53 hC
  have hvalImpl : ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsAdmissibleImpl := fun R' _ ρ =>
    ((matInProof_7.genusInProof R g C hC).2.2.2.2.2.1 R' ρ).1
  choose P m hSubringGtMvPolynomial using fun S : Finset ℕ => hunitInProof_4 R g C S hg finsuppSingle_53 hC
  have hDualNumberIdentity_5 : ∀ S : Finset ℕ, ∀ b b' : Fin (2 * g) → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
      IsUnit (MvPolynomial.aeval b (m S)) →
      (∀ i, MvPolynomial.aeval b (P S i) = 0 ∧ MvPolynomial.aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst hu hP
    have hMvPolynomial_12 : ∀ p : MvPolynomial (Fin (2 * g)) R,
        (MvPolynomial.aeval b p).fst = (MvPolynomial.aeval b' p).fst := by
      intro p
      have e := fun c : Fin (2 * g) → DualNumber K =>
        MvPolynomial.comp_aeval_apply c (TrivSqZeroExt.fstHom R K K) p
      simp only [TrivSqZeroExt.fstHom_apply] at e
      rw [e b, e b']
      simp only [hfst]
    have hu' : IsUnit (MvPolynomial.aeval b' (m S)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← hMvPolynomial_12]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
    obtain ⟨C₁, h₁⟩ := (hSubringGtMvPolynomial S (DualNumber K) (algebraMap R (DualNumber K)) b).2 ⟨hu, fun i => (hP i).1⟩
    obtain ⟨C₂, h₂⟩ := (hSubringGtMvPolynomial S (DualNumber K) (algebraMap R (DualNumber K)) b').2 ⟨hu', fun i => (hP i).2⟩
    refine dualNumber_36 (DualNumber K) g (C.map (algebraMap R (DualNumber K))) C₁ C₂ S (Ideal.span {DualNumber.eps}) b b'
      hg (isUnitSmall_2 (algebraMap R (DualNumber K)) finsuppSingle_53) (hvalImpl _ (algebraMap R (DualNumber K))) ?_ ?_ h₁ h₂
    · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
      simp
    · intro h
      rw [Ideal.mem_span_singleton']
      refine ⟨TrivSqZeroExt.inl (b h - b' h).snd, ?_⟩
      ext <;> simp [hfst h]
  choose Z T hZImpl hT using fun S => hIso R K (Fin (2 * g)) (Fin (4 * g)) (P S) (m S) (hDualNumberIdentity_5 S)
  set cells := (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) with hdescInProof_4
  refine ⟨cells.biUnion (fun S => T S ∪ (Z S).biUnion
    (fun z => Finset.univ.image z ∪ {(MvPolynomial.aeval z (m S))⁻¹})), fun R' hR' => ?_⟩
  have hTS : ∀ S ∈ cells, (T S : Set K) ⊆ R' := fun S hS x hx =>
    hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_left _ hx⟩)
  have hmem : ∀ S ∈ cells, ∀ z ∈ Z S, (∀ i, z i ∈ R') ∧ (MvPolynomial.aeval z (m S))⁻¹ ∈ R' := by
    intro S hS z hz
    refine ⟨fun i => hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)⟩), hR'
      (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)⟩)⟩
  set InrInlCondition := C.map (algebraMap R R') with subfieldInvFun
  have aevalElim_16 : ∀ S ∈ cells, ∀ z : Fin (2 * g) → R', (fun i => (z i : K)) ∈ Z S → ∃ C', InrInlCondition.SmoothMatrixMembershipCondition S z C' := by
    intro S hS z hz
    obtain ⟨hNeInProof, hP0⟩ := (hZImpl S _).1 hz
    have key : ∀ p : MvPolynomial (Fin (2 * g)) R,
        ((p.eval₂ (algebraMap R R') z : R') : K) = MvPolynomial.aeval (fun i => (z i : K)) p := fun p =>
      MvPolynomial.comp_aeval_apply z R'.val p
    refine (hSubringGtMvPolynomial S R' (algebraMap R R') z).2 ⟨?_, fun i => Subtype.val_injective ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨_, (hmem S hS _ hz).2⟩ (Subtype.val_injective ?_)
      rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
      exact mul_inv_cancel₀ hNeInProof
    · rw [key, hP0 i]
      simp
  let ι := Σ S : cells, {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1}
  have : ∀ S : cells, Finite {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1} := fun S =>
    Finite.of_injective (fun z => (⟨_, z.2⟩ : Z S.1)) (by
      intro z z' h
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have : Finite ι := inferInstance
  choose D hD using fun a : ι => aevalElim_16 a.1.1 a.1.2 a.2.1 a.2.2
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => D (e.symm k), fun k => ⟨(e.symm k).2.1, ?_⟩, ?_⟩
  · rw [(hD (e.symm k)).1.2.2.1]
    exact hD (e.symm k)
  · intro L _ ρ S b D' hD'
    rw [arithmeticGenusEq_2] at hD'
    have hS : S ∈ cells := by
      have h := rangeMembership_47 hD'.1.2.1
      rwa [hD'.1.2.2.1] at h
    obtain ⟨hu, hP⟩ := (hSubringGtMvPolynomial S L (ρ.comp (algebraMap R R')) b).1 ⟨D', hD'⟩
    obtain ⟨z, hz, rfl⟩ := hT S R' (hTS S hS) L ρ b hu.ne_zero hP
    let a : ι := ⟨⟨S, hS⟩, ⟨z, hz⟩⟩
    refine ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 := ((hSLImpl R' g InrInlCondition hg (isUnitSmall_2 (algebraMap R R') finsuppSingle_53) (hvalImpl R' _)).1 S z (D a) (hD a).1).2.2 L ρ
    rw [subfieldInvFun, arithmeticGenusEq_2] at h1
    exact ((hSLImpl L g (C.map (ρ.comp (algebraMap R R'))) hg (isUnitSmall_2 (ρ.comp (algebraMap R R')) finsuppSingle_53) (hvalImpl L _)).1 S (ρ ∘ z) _
      h1).2.1 D' hD'.1

end Arithmetic.MilnorWood.GenusImpl.NormalForms
