module
public import P.FaltingsHeightBounds.ThetaAffineCharts.NumberFieldLogCondition

noncomputable section

namespace Arithmetic.AbelianHeights

open IntermediateField Polynomial Module

private lemma abelianVarietyIsInertiaAt {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : AbelianVariety.IsInertiaAt w γ) :
    AbelianVariety.IsInertiaAt w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, hNumberFieldEqBy⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := hNumberFieldEqBy (δ z) hz
    simpa using h

private lemma xIdentity_110 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x = x) :
    ∀ x ∈ adjoin K S, γ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hγ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma adjoinMembership_20 {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x ∈ adjoin K S) :
    ∀ x ∈ adjoin K S, γ x ∈ adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    rw [show (algebraMap K (AlgebraicClosure ℚ)) x = (x : AlgebraicClosure ℚ) from rfl, hγ x]
    exact IntermediateField.algebraMap_mem _ x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma factorialBound_64 {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem intermediateFieldAlgebraicClosure_4 : IntermediateFieldAlgebraicClosure_26 := by
  intro K L _ hKL
  classical
  set SubgroupZModCondition : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ SubgroupZModCondition := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K SubgroupZModCondition := FiniteDimensional.right ℚ K SubgroupZModCondition
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K SubgroupZModCondition
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K SubgroupZModCondition
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have hALeL : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K SubgroupZModCondition _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have rEqZero : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have haE : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨rEqZero, minpoly.aeval K a⟩
  have hAlgebraicClosure_7 : SubgroupZModCondition = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map SubgroupZModCondition.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K SubgroupZModCondition = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hFinrankEqBy_6 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ SubgroupZModCondition := hx
    rw [hAlgebraicClosure_7] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ haE) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K SubgroupZModCondition := (Module.finrank_mul_finrank ℚ K SubgroupZModCondition).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have hFinrankEqFinrankPos_15 : 1 ≤ finrank K SubgroupZModCondition := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K SubgroupZModCondition).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ hFinrankEqBy_6
      _ ≤ _ := factorialBound_64 hK hFinrankEqFinrankPos_15
  · intro σ hσ x hx
    refine adjoinMembership_20 σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let hKEquiv : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨rEqZero, ?_⟩
    have h := Polynomial.aeval_algHom_apply hKEquiv r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ hToSubfieldIdentity hSubalgebraIdentity_14 x hx
    refine xIdentity_110 γ hToSubfieldIdentity (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set restrictScalarsInProof_5 := δ.restrictScalars ℚ
    have hTrdegEqBy : ∀ x : K, restrictScalarsInProof_5 x = x := fun x => δ.commutes x
    have hAlgebraicClosure_12 : ∀ x : K, ((restrictScalarsInProof_5.trans γ).trans restrictScalarsInProof_5.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, hTrdegEqBy, hToSubfieldIdentity]
      exact restrictScalarsInProof_5.symm_apply_eq.2 (hTrdegEqBy x).symm
    have hfix := hw _ hAlgebraicClosure_12 (abelianVarietyIsInertiaAt hTrdegEqBy hSubalgebraIdentity_14) a hALeL
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (restrictScalarsInProof_5.symm_apply_eq.1 hfix).symm
    rw [← show restrictScalarsInProof_5 a = r from hδ]
    exact h.symm
end Arithmetic.AbelianHeights
