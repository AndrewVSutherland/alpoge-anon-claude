import P.AbcPolynomialMethod.FieldCountingCorollaries.CountingFieldsCondition
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

section

noncomputable section

namespace ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_5
open CountingFields NumberField Module IsDedekindDomain IntermediateField

theorem permCongrEqCycleType {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (g : Equiv.Perm α) : (e.permCongr g).cycleType = g.cycleType := by
  have h : e.permCongr g = g.extendDomain
      (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : β => True) fun _ => trivial).symm) := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, Equiv.Perm.cycleType_extendDomain]

instance instNumberFieldNormalClosure (K : Subfields) :
    NumberField (normalClosure ℚ K.1 (AlgebraicClosure ℚ)) := {}

theorem indexEqMultisetEquiv (K : Subfields) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    index K τ = multisetEquiv K.1 (τ.restrictNormal (normalClosure ℚ K.1 (AlgebraicClosure ℚ))) := by
  classical
  set L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  let e := normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)
  have permInProof_11 : (AlgEquiv.arrowCongr AlgEquiv.refl τ : Equiv.Perm (K.1 →ₐ[ℚ] AlgebraicClosure ℚ)) =
      e.permCongr (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L)) := by
    refine Equiv.ext fun f => AlgHom.ext fun x => ?_
    change τ (f x) = ((τ.restrictNormal L (e.symm f x) : L) : AlgebraicClosure ℚ)
    rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
      IntermediateField.algebraMap_apply]
    rfl
  unfold index multisetEquiv
  rw [permInProof_11]
  congr 2
  convert permCongrEqCycleType e (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L))

theorem valuationIdentity_36 (L : Type) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal := by
  have realInProof_45 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime realInProof_45.ne_zero).mpr realInProof_45
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have h0 : (x : 𝓞 L) = 0 := by simpa using Ideal.mem_comap.mp hx
      rw [Int.cast_eq_zero.mp h0]
      exact zero_mem _)
  have h1 : (p : ℤ) ∈ Q.under ℤ := by
    rw [hQp]
    exact Ideal.mem_span_singleton_self _
  have hmem : (p : 𝓞 L) ∈ Q := by
    have h2 := Ideal.mem_comap.mp h1
    rwa [map_natCast] at h2
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hmem)

end ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_5

namespace ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory
open CountingFields NumberField IntermediateField CountingFieldsCondition_5

theorem normalClosureAlgebraicClosure : CountingFieldsCondition_5 := by
  intro atTopAlgebraMap le K p hp hpd
  classical
  let L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  obtain ⟨w, hw⟩ := valuationIdentity_36 L hp
  have hNeInProof : Nonempty (K.1 →ₐ[ℚ] L) :=
    ⟨(normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)).symm K.1.val⟩
  obtain ⟨σ, hσ, algebraMapInProof_146⟩ := atTopAlgebraMap K.1 L w p hNeInProof hp hw hpd
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (E := AlgebraicClosure ℚ) σ
  refine ⟨τ, ?_, ?_⟩
  · rw [indexEqMultisetEquiv]
    exact algebraMapInProof_146
  · rw [indexEqMultisetEquiv]
    exact le K.1 L w p _ hp hw hσ

end ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory
