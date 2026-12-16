module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.BombieriLangHeights.IdealSheafHeights.Derivation
public import P.BombieriLangHeights.IdealSheafHeights.CardIdentity
public import P.BombieriLangHeights.IdealSheafHeights.ValuationEqIdeal

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open MvPolynomial Arithmetic.CharZeroIntermediateFieldCondition_4.ArithmeticCardConditionCarrier GCondition_8

theorem gCondition : GCondition_8 := by
  intro pole place comap K M ι _ _ _ _ _ _ n τ R D H ρ hτ polePlace hKM naturalInProof_41 succAboveInProof_3 hRMembership computableInProof_142 hH0 realInProof_52 isIntegralInProof_189 hρ
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t, ht⟩ := polePlace
  obtain ⟨g, hg⟩ := succAboveInProof_3
  set u : Finset M := t.image (algebraMap K M) ∪ g ∪ Finset.univ.biUnion (fun j => g.image (D j)) ∪ {ρ}
  set K₁ := IntermediateField.adjoin ℚ (u : Set M)
  have hu : ∀ y ∈ u, y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hsK : ∀ j, ∀ x ∈ (g : Set M), x ∈ K₁ ∧ D j x ∈ K₁ := by
    intro j x hx
    refine ⟨hu x (by simp [u, Finset.mem_coe.mp hx]), hu _ ?_⟩
    simp only [u, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    exact Or.inl (Or.inr ⟨j, Finset.mem_univ _, x, hx, rfl⟩)
  have hMulBound_24 : ∀ x ∈ (g : Set M), x ∈ R := fun x hx => hg ▸ Algebra.subset_adjoin hx
  have hToSubalgebraEqBy : R ≤ K₁.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le fun x hx => hu x (by simp [u, Finset.mem_coe.mp hx])
  have hTowerTopOfSubalgebraLe_3 : ρ ∈ K₁ := hu ρ (by simp [u])
  have hAlgebraMapEqBy_36 : ∀ x : K, algebraMap K M x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K) := ht ▸ IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hu _ (by simp [u, Finset.mem_coe.mp hx])
    | algebraMap q => rw [← IsScalarTower.algebraMap_apply]; exact K₁.algebraMap_mem q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  set F := IntermediateField.adjoin ℚ (g : Set M)
  have injectiveAlgebraMap_26 : R ≤ F.toSubalgebra := by
    rw [← hg]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have hstab : ∀ j, ∀ y ∈ K₁, D j y ∈ K₁ := fun j y hy =>
    aevalMembershipDerivativeMem (D j) F K₁ (cMembership_8 (D j) K₁ g (hsK j)) hy
      (IsAlgebraic.tower_top_of_subalgebra_le injectiveAlgebraMap_26 (naturalInProof_41 y)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let d := fun j => derivationInProof_47 (D j) K₁ (hstab j)
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : M), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : M)) hab)),
      fun r => ⟨⟨⟨r, hToSubalgebraEqBy r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R M).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* M).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* M) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : M) → IsIntegral R₁ y := fun y hy =>
    isIntegralInProof_89 φ (K₁.val : K₁ →+* M) hinj hcomp hy
  have hIntermediateFieldEqBy_6 : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (u : Set M),
      u.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hu y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have hByIdentity_217 : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, hToSubalgebraEqBy hr⟩, rfl⟩]
    exact ⟨g, hg⟩
  have hIsAlgebraicIdentity_14 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* M) hinj hcomp).mp (naturalInProof_41 y)
  have hTowerTopOfSubalgebraLe_2 : H ∈ K₁ := hToSubalgebraEqBy computableInProof_142
  have hSizeLePow : ¬ IsIntegral R₁ (⟨ρ, hTowerTopOfSubalgebraLe_3⟩ : K₁) := fun h =>
    hρ (by simpa using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* M) hcomp h)
  obtain ⟨s, T, v, hT, aevalPderiv_4, shiftInProof_7, differentiableOnEqExp, z, hz, hzPImpl⟩ := valuationEqIdeal pole place R₁ d ⟨H, hTowerTopOfSubalgebraLe_2⟩ ⟨ρ, hTowerTopOfSubalgebraLe_3⟩ hIntermediateFieldEqBy_6
    hIsAlgebraicIdentity_14 hByIdentity_217 (fun j r hr => hint _ (by simpa [d] using hRMembership j _ hr)) computableInProof_142 (fun e => hH0 (congrArg Subtype.val e))
    (fun j => hint _ (by simpa [d] using realInProof_52 j)) (hint _ (by simpa using isIntegralInProof_189)) hSizeLePow
  have : Algebra.IsAlgebraic K M := hKM
  have : Algebra.IsAlgebraic K₁ M := ⟨fun y => IsAlgebraic.tower_top_of_subalgebra_le hToSubalgebraEqBy (naturalInProof_41 y)⟩
  obtain rfl := cardIdentity_37 (M := M) hτ hT
  obtain ⟨O, hO⟩ := comapEqW_2 (K₁.val : K₁ →+* M) v.valuationSubring
  have hmem : ∀ y : K₁, (y : M) ∈ O ↔ v y ≤ 1 := fun y => by
    rw [← Valuation.mem_valuationSubring_iff, ← hO, ValuationSubring.mem_comap]
    rfl
  have hAbsurdIdentity : ρ ∉ O := fun h => absurd ((hmem ⟨ρ, hTowerTopOfSubalgebraLe_3⟩).mp h) (not_le.mpr shiftInProof_7)
  have hdivImpl : V.SchemeSetting.IsDivisorial ℚ (s + 1) O := by
    refine ⟨fun a => (hmem (algebraMap ℚ K₁ a)).mpr (aevalPderiv_4 _ (R₁.algebraMap_mem a)),
      fun h => hAbsurdIdentity (h ▸ ValuationSubring.mem_top _), fun i => (z i : M), fun i => (hmem (z i)).mpr (hz i),
      fun P hP => ?_⟩
    have hP1 := hzPImpl P hP
    have hy0 : aeval z P ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
    have hvalImpl : aeval (fun i => (z i : M)) P = ((aeval z P : K₁) : M) := (comp_aeval_apply (f := z) K₁.val P).symm
    erw [hvalImpl]
    refine oneIdentity_201 O.valuation (fun h => hy0 (Subtype.val_injective h))
      ((O.valuation_le_one_iff _).mpr ((hmem _).mpr hP1.le)) ((O.valuation_le_one_iff _).mpr ?_)
    rw [← IntermediateField.coe_inv, hmem, map_inv₀, hP1, inv_one]
  refine ⟨O, comap K M (s + 1) O hKM hdivImpl, fun r hr => (hmem ⟨r, hToSubalgebraEqBy hr⟩).mpr (aevalPderiv_4 _ hr), hAbsurdIdentity, fun j x => ?_⟩
  exact (hmem (d j ⟨_, hAlgebraMapEqBy_36 x⟩ / ⟨_, hAlgebraMapEqBy_36 x⟩)).mpr (differentiableOnEqExp j _)

end Arithmetic.CompleteVarieties.IdealSheafHeights
