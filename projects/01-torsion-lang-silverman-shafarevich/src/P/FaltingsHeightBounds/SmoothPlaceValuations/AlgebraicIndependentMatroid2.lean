module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldAlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
open Dual

theorem isAlgebraicInProof_56 {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

theorem isAlgebraicInProof_10 {κ : Type} [Field κ] {M M' : Subfield κ} (h : M ≤ M') {x : κ} (hx : IsAlgebraic M x) :
    IsAlgebraic M' x :=
  isAlgebraicInProof_56 (Subfield.inclusion h) (fun a b e => Subtype.ext (congrArg (fun y : M' => (y : κ)) e :))
    (fun _ => rfl) hx

private theorem rangeLtG {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : ¬Function.Injective U) :
    (Set.range U).encard < g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  have hcard : (Finset.univ.image U).card < g := by
    refine lt_of_le_of_ne (by simpa using Finset.card_image_le (s := Finset.univ) (f := U)) fun h => hU ?_
    have h' : (Finset.univ.image U).card = (Finset.univ : Finset (Fin g)).card := by simpa using h
    exact Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp h')
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private theorem rangeEqG {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

theorem algebraicIndependentMatroid_8 : SubfieldAlgebraicIndependent_6 := by
  intro κ _ K g T U hT hU
  classical
  let FlipCondition := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, hIsAlgebraicEqBy_4⟩ :=
    AlgebraicIndependent.matroid_isFlat_iff.mp (FlipCondition.isFlat_closure (X := Set.range U))
  have hC : ∀ x, x ∈ S ↔ x ∈ FlipCondition.closure (Set.range U) := fun x => by rw [← hS]; rfl
  have inv_mem : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx =>
    (hC _).2 (hIsAlgebraicEqBy_4 _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : S))))
  let κ' : Subfield κ := { S.toSubring with inv_mem' := inv_mem }
  let φ : κ' →+* S :=
    { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have closed : ∀ x, IsAlgebraic κ' x → x ∈ κ' := fun x hx =>
    (hC x).2 (hIsAlgebraicEqBy_4 x (isAlgebraicInProof_56 φ (fun a b e => Subtype.ext (congrArg Subtype.val e)) (fun _ => rfl) hx))
  obtain ⟨i, hi⟩ : ∃ i, T i ∉ FlipCondition.closure (Set.range U) := by
    by_contra! hallImpl
    have hsub : Set.range T ⊆ FlipCondition.closure (Set.range U) := by
      rintro _ ⟨i, rfl⟩
      exact hallImpl i
    have h1 : FlipCondition.eRk (Set.range T) = g := by
      rw [Matroid.Indep.eRk_eq_encard (AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range),
        rangeEqG T hT.injective]
    have h2 : FlipCondition.eRk (Set.range U) < g := by
      by_cases hinj : Function.Injective U
      · have hDepPos_3 : ¬FlipCondition.Indep (Set.range U) := fun h =>
          hU ((algebraicIndependent_subtype_range hinj).mp (AlgebraicIndependent.matroid_indep_iff.mp h))
        have hNeInProof := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U)).not.mp hDepPos_3
        have hle := FlipCondition.eRk_le_encard (Set.range U)
        rw [rangeEqG U hinj] at hNeInProof hle
        exact lt_of_le_of_ne hle hNeInProof
      · exact (FlipCondition.eRk_le_encard _).trans_lt (rangeLtG U hinj)
    have h3 := FlipCondition.eRk_mono hsub
    rw [Matroid.eRk_closure_eq, h1] at h3
    exact absurd h3 (not_le.mpr h2)
  refine ⟨κ', i, fun k hk => ?_, ?_, closed, fun halg => hi ((hC _).1 (closed _ halg))⟩
  · show k ∈ S
    exact S.algebraMap_mem (⟨k, hk⟩ : K)
  · rintro _ ⟨j, rfl⟩
    show U j ∈ S
    exact (hC _).2 (FlipCondition.subset_closure (Set.range U) (by simp [FlipCondition]) ⟨j, rfl⟩)

end Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
