module
public import P.EffectiveHeightBounds.WittMinpolySplitting.ArithmeticAbelianHeightsCondition
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial
open scoped TensorProduct

namespace DependentEqnMvPolynomialDependent

variable {ι : Type} [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (K : Type) [Field K]

private abbrev freeRing : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev MvPolynomialDependentCarrier : Type := MvPolynomial (V.dependent ⊕ Unit) (V.freeRing K)

private def coordImpl (l : ι) : V.MvPolynomialDependentCarrier K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.MvPolynomialDependentCarrier K := aeval (V.coordImpl K)

private def dependentInProof_11 : V.dependent ⊕ Unit → V.MvPolynomialDependentCarrier K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev adjoinRootMaximalIdeal : Type := V.MvPolynomialDependentCarrier K ⧸ Ideal.span (Set.range (V.dependentInProof_11 K))

private theorem pderivEqLift_2 (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.coordImpl K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold coordImpl
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases halImpl : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext halImpl
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => halImpl (by rw [e])
      simp [Ne.symm halImpl, Ne.symm this]
  · have halImpl : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm halImpl]

private theorem pderivEqLift (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.coordImpl K l from aeval_X _ _, V.pderivEqLift_2 K a l]

private theorem pderivEqZero_29 (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.coordImpl K l from aeval_X _ _]
    unfold coordImpl
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def preSubmersivePresentationFreeRing : Algebra.PreSubmersivePresentation (V.freeRing K) (V.adjoinRootMaximalIdeal K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.dependentInProof_11 K) id Function.injective_id

private theorem jacobiMatrixEqPderiv (i j : V.dependent ⊕ Unit) :
    (V.preSubmersivePresentationFreeRing K).jacobiMatrix i j = pderiv i (V.dependentInProof_11 K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobiMatrixEqLift : (V.preSubmersivePresentationFreeRing K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.preSubmersivePresentationFreeRing K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobiMatrixEqPderiv, dependentInProof_11, pderivEqZero_29]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobiMatrixEqPderiv, dependentInProof_11, pderivEqLift, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobiMatrixEqPderiv, dependentInProof_11, pderivEqZero_29, pderiv_X]

private theorem isUnitAlgebraMap_2 : IsUnit (algebraMap (V.MvPolynomialDependentCarrier K) (V.adjoinRootMaximalIdeal K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.MvPolynomialDependentCarrier K) (V.adjoinRootMaximalIdeal K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.MvPolynomialDependentCarrier K) (V.adjoinRootMaximalIdeal K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def submersivePresentationFreeRing : Algebra.SubmersivePresentation (V.freeRing K) (V.adjoinRootMaximalIdeal K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.preSubmersivePresentationFreeRing K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.jacobiMatrixEqLift K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.isUnitAlgebraMap_2 K), V.isUnitAlgebraMap_2 K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.hMatrixDivisibility))

private theorem isReducedInProof_5 : IsReduced (V.adjoinRootMaximalIdeal K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.freeRing K) (V.adjoinRootMaximalIdeal K) :=
    (V.submersivePresentationFreeRing K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.freeRing K)
  have : IsReduced (L ⊗[V.freeRing K] V.adjoinRootMaximalIdeal K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.freeRing K) (A := L) (B := V.adjoinRootMaximalIdeal K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.adjoinRootMaximalIdeal K) (Algebra.ofId (V.freeRing K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.freeRing K) (V.adjoinRootMaximalIdeal K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.freeRing K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem castRingHomMemIdeal (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.dependentInProof_11 K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let freeRingLocalization : V.freeRing K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.MvPolynomialDependentCarrier K →+* Localization.Away δ := eval₂Hom freeRingLocalization
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, freeRingLocalization, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.coordImpl K l from aeval_X _ _]
      unfold coordImpl
      split_ifs with h <;> simp [χ, freeRingLocalization]
  have hIJ : Ideal.span (Set.range (V.dependentInProof_11 K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [dependentInProof_11, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [dependentInProof_11, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
        map_one, hχ]
      have : χ (X (Sum.inr ())) = IsLocalization.Away.invSelf δ := by simp [χ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
  have hf' := hIJ hmem
  rw [Ideal.mem_comap, hχ,
    IsLocalization.mem_map_algebraMap_iff (Submonoid.powers δ) (Localization.Away δ)] at hf'
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers δ) (Localization.Away δ)] at h
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h
  refine ⟨j + k, ?_⟩
  have : δ ^ (j + k) * f = δ ^ j * a := by
    simp only at hc
    rw [← hc]; ring
  rw [this]
  exact J.mul_mem_left _ ha

end DependentEqnMvPolynomialDependent

private theorem aMembership_59 {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open DependentEqnMvPolynomialDependent in
theorem idealQuotient_6 : MvPolynomialAevalCondition_34 := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.dependentInProof_11 K)))
      (V.dependentInProof_11 K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.dependentInProof_11 K))) (V.lift K f) = 0 := by
    have := V.isReducedInProof_5 K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 hWeightedHomogeneousComponent
    have : 𝔭.IsPrime := hWeightedHomogeneousComponent
    obtain ⟨S, _, φ, hφ⟩ := aMembership_59 𝔭
    let ψ : V.MvPolynomialDependentCarrier K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.MvPolynomialDependentCarrier K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.coordImpl K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.coordImpl K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have hIdealSpan : ∀ j, ψ (V.dependentInProof_11 K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.coordImpl K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact hIdealSpan (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.coordImpl K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := hIdealSpan (Sum.inr ())
      simp [dependentInProof_11, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.dependentInProof_11 K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.castRingHomMemIdeal K f hmem

end Arithmetic.AbelianHeights
