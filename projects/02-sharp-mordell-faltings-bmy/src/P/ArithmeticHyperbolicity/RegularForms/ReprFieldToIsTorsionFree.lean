import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace charZeroRingHomMap

open MvPolynomial

abbrev mvPolynomialInProof_96 (n : ℕ) : Type := FractionRing (MvPolynomial (Fin n) ℂ)

abbrev Ω (n : ℕ) : Type := AlgebraicClosure (mvPolynomialInProof_96 n)

def T (n : ℕ) (i : Fin n) : Ω n :=
  algebraMap (mvPolynomialInProof_96 n) (Ω n) (algebraMap (MvPolynomial (Fin n) ℂ) (mvPolynomialInProof_96 n) (X i))

theorem isTranscendenceBasisInProof_28 (n : ℕ) : IsTranscendenceBasis ℂ (T n) := by
  have := IsLocalization.isAlgebraic (mvPolynomialInProof_96 n) (nonZeroDivisors (MvPolynomial (Fin n) ℂ))
  have h1 : IsTranscendenceBasis ℂ (algebraMap (MvPolynomial (Fin n) ℂ) (mvPolynomialInProof_96 n) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).algebraMap_comp
  exact h1.algebraMap_comp (S := mvPolynomialInProof_96 n) (A := Ω n)

theorem isTranscendenceBasisInProof_30 {E : Type} [Field E] [Algebra ℂ E]
    (F : IntermediateField ℂ E) {ι : Type} (v : ι → F)
    (h : IsTranscendenceBasis ℂ (F.val ∘ v)) : IsTranscendenceBasis ℂ v := by
  refine ⟨h.1.of_comp F.val, fun s hs hvs => ?_⟩
  have hinj : Function.Injective F.val := F.val.injective
  have hs1 : AlgebraicIndependent ℂ (F.val ∘ fun x : s => (x : F)) := hs.map' hinj
  have hs2Impl : AlgebraicIndepOn ℂ id (F.val '' s) :=
    (algebraicIndependent_image hinj.injOn).mp hs1
  have h3 := h.2 (F.val '' s) hs2Impl (by rw [Set.range_comp]; exact Set.image_mono hvs)
  rw [Set.range_comp] at h3
  exact Set.image_injective.mpr hinj h3

end charZeroRingHomMap

open charZeroRingHomMap in
theorem charZeroRingHomMap : IsAlgClosedDerivationCondition := by
  intro L K _ _ _ _ n τ hX hτ
  obtain ⟨X⟩ := hX
  classical
  let E := IntermediateField.adjoin L (Set.range τ)
  have hgi : Function.Injective ((algebraMap (MvPolynomial (Fin n) ℂ) (mvPolynomialInProof_96 n)).comp
      (MvPolynomial.map (algebraMap L ℂ))) :=
    (IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (algebraMap L ℂ).injective)
  let ψ : E →+* Ω n := (algebraMap (mvPolynomialInProof_96 n) (Ω n)).comp
    ((IsFractionRing.lift hgi).comp hτ.1.reprField.toRingHom)
  let _ : Algebra E (Ω n) := ψ.toAlgebra
  have : Algebra.IsAlgebraic E K := hτ.isAlgebraic_field
  have : FaithfulSMul E (Ω n) :=
    (faithfulSMul_iff_algebraMap_injective E (Ω n)).mpr ψ.injective
  have : Module.IsTorsionFree E (Ω n) := FaithfulSMul.to_isTorsionFree _ _
  have : Module.IsTorsionFree E K := FaithfulSMul.to_isTorsionFree _ _
  let pairIdentity : K →ₐ[E] Ω n := IsAlgClosed.lift
  let toOverBaseChange : K →+* Ω n := pairIdentity.toRingHom
  have hConstantCoeffEqZero : ∀ e : E, toOverBaseChange (e : K) = ψ e := fun e => pairIdentity.commutes e
  have hL : ∀ a : L, toOverBaseChange (algebraMap L K a) = algebraMap ℂ (Ω n) (algebraMap L ℂ a) := by
    intro a
    have h1 : algebraMap L K a = ((algebraMap L E a : E) : K) := rfl
    rw [h1, hConstantCoeffEqZero]
    show algebraMap (mvPolynomialInProof_96 n) (Ω n) (IsFractionRing.lift hgi (hτ.1.reprField (algebraMap L E a))) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L (MvPolynomial (Fin n) L)
      (FractionRing (MvPolynomial (Fin n) L)), IsFractionRing.lift_algebraMap]
    simp only [RingHom.comp_apply, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hT : ∀ i, toOverBaseChange (τ i) = T n i := by
    intro i
    have hmem : τ i ∈ E := IntermediateField.subset_adjoin L _ ⟨i, rfl⟩
    have h1 : τ i = ((⟨τ i, hmem⟩ : E) : K) := rfl
    rw [h1, hConstantCoeffEqZero]
    have hr : hτ.1.reprField ⟨τ i, hmem⟩ =
        algebraMap (MvPolynomial (Fin n) L) (FractionRing (MvPolynomial (Fin n) L))
          (MvPolynomial.X i) := by
      apply hτ.1.aevalEquivField.injective
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
        MvPolynomial.aeval_X]
      exact congrArg Subtype.val (hτ.1.aevalEquivField.apply_symm_apply _)
    show algebraMap (mvPolynomialInProof_96 n) (Ω n) (IsFractionRing.lift hgi (hτ.1.reprField ⟨τ i, hmem⟩)) = _
    rw [hr, IsFractionRing.lift_algebraMap]
    simp [T]
  let A : IntermediateField ℂ (Ω n) := IntermediateField.adjoin ℂ (Set.range (toOverBaseChange ∘ X.x))
  have hA : ∀ k, toOverBaseChange k ∈ A := by
    let S : Subfield K := A.toSubfield.comap toOverBaseChange
    let matrixInProof_34 : IntermediateField L K := S.toIntermediateField (fun a => by
      show toOverBaseChange (algebraMap L K a) ∈ A
      rw [hL]
      exact A.algebraMap_mem _)
    have hle : IntermediateField.adjoin L (Set.range X.x) ≤ matrixInProof_34 :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨b, rfl⟩
        exact IntermediateField.subset_adjoin ℂ _ ⟨b, rfl⟩)
    rw [X.adjoin_x] at hle
    intro k
    exact hle IntermediateField.mem_top
  let φ : K →+* A := toOverBaseChange.codRestrict A hA
  refine ⟨A, inferInstance, inferInstance, φ, fun a => ?_, ⟨?_⟩, ?_⟩
  · apply Subtype.ext
    exact hL a
  · refine { M := X.M, x := φ ∘ X.x, x_zero := ?_, x_ne := ?_, adjoin_x := ?_ }
    · simp [X.x_zero]
    · intro b
      exact (map_ne_zero φ).mpr (X.x_ne b)
    · rw [eq_top_iff]
      intro y _
      have hy : (y : Ω n) ∈
          (IntermediateField.adjoin ℂ (Set.range (φ ∘ X.x))).map A.val := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]
        exact y.2
      rw [← SetLike.mem_coe, IntermediateField.coe_map] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hZEqSubtype : z = y := Subtype.ext hzy
      exact hZEqSubtype ▸ hz
  · apply isTranscendenceBasisInProof_30 A (φ ∘ τ)
    have h1 : A.val ∘ (φ ∘ τ) = T n := funext fun i => hT i
    rw [h1]
    exact isTranscendenceBasisInProof_28 n

end Arithmetic.RegularForms
