import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialIsHomogeneousCondition

namespace AbelianSetting

namespace SubgroupOfCondition

open MvPolynomial

theorem aevalEqZero_17 {k E L : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] [Field L]
    [Algebra k L] {N : ℕ} (S : Set (MvPolynomial (Fin N) k)) (x : Fin N → L) (hx : ∀ s ∈ S, aeval x s = 0)
    (a : MvPolynomial (Fin N) k) (ha : ∀ y : Fin N → E, (∀ s ∈ S, aeval y s = 0) → aeval y a = 0) :
    aeval x a = 0 := by
  classical
  by_contra hxa
  set σ := Fin N ⊕ Unit
  let φ : MvPolynomial σ k →ₐ[k] L := aeval (Sum.elim x fun _ => (aeval x a)⁻¹)
  let I : Ideal (MvPolynomial σ k) :=
    Ideal.span ((rename Sum.inl '' S) ∪ {rename Sum.inl a * X (Sum.inr ()) - 1})
  have hRingHomEqBy_3 : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro p (⟨s, hs, rfl⟩ | hp)
    · simp [φ, aeval_rename, Function.comp_def, hx s hs]
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      simp [φ, aeval_rename, Function.comp_def, hxa]
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ k) ∈ RingHom.ker φ := hRingHomEqBy_3 (h ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨PrimrecConstCondition, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : Field (MvPolynomial σ k ⧸ PrimrecConstCondition) := Ideal.Quotient.field PrimrecConstCondition
  haveI : Algebra.FiniteType k (MvPolynomial σ k ⧸ PrimrecConstCondition) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k PrimrecConstCondition)
      (Ideal.Quotient.mkₐ_surjective k PrimrecConstCondition)
  haveI : Module.Finite k (MvPolynomial σ k ⧸ PrimrecConstCondition) :=
    finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ PrimrecConstCondition) := inferInstance
  let ψ : MvPolynomial σ k →ₐ[k] E :=
    (IsAlgClosed.lift (R := k) (S := MvPolynomial σ k ⧸ PrimrecConstCondition) (M := E)).comp (Ideal.Quotient.mkₐ k PrimrecConstCondition)
  have hψ : ∀ p ∈ PrimrecConstCondition, ψ p = 0 := fun p hp => by
    simp [ψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have hIdealSpan : ∀ p ∈ I, ψ p = 0 := fun p hp => hψ p (hIM hp)
  have hAnalyticAtEqContDiffAtImplicit : ψ = aeval (ψ ∘ X) := aeval_unique ψ
  let y : Fin N → E := fun i => ψ (X (Sum.inl i))
  have hy : ∀ p : MvPolynomial (Fin N) k, aeval y p = ψ (rename Sum.inl p) := fun p => by
    rw [hAnalyticAtEqContDiffAtImplicit, aeval_rename]; rfl
  have hyS : ∀ s ∈ S, aeval y s = 0 := fun s hs => by
    rw [hy]; exact hIdealSpan _ (Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩))
  have h0 := hIdealSpan (rename Sum.inl a * X (Sum.inr ()) - 1)
    (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
  rw [map_sub, map_mul, map_one, ← hy, ha y hyS, zero_mul, zero_sub] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

end SubgroupOfCondition

end AbelianSetting
