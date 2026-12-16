import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ToRatAlgebraDivisionRingTheory
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem adjoinInProof_9 [Algebra k Ω] [Algebra k R] (h : MvPolynomialAevalCondition k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem adjoinSubalgebra [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : MvPolynomialAevalCondition k Ω) : MvPolynomialAevalCondition k R := fun _ => adjoinInProof_9 h (j.comp (Subalgebra.val _))
theorem adjoinAlgebraMapInProof [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : MvPolynomialAevalCondition k Ω) (b : MvPolynomialAevalCondition Ω R) : MvPolynomialAevalCondition k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact adjoinInProof_9 a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem adjoinSubalgebra_2 [Algebra Ω R] (h : MvPolynomialAevalCondition Ω R) : NumberFieldHeightOneSpectrum Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem vanishingIdealIff (pow : NumberFieldSubfieldCondition) (fpImpl : GeneralTypeIntermediateField) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (fromBlocksIdentity : ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → MvPolynomialAevalCondition k W → Algebra.IsAlgebraic k W) (a : MvPolynomialAevalCondition k Ω) (b : MvPolynomialAevalCondition Ω R) (g : GeneralType Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := fpImpl k Ω R (adjoinSubalgebra_2 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, subalgebraEqTop, al⟩ := h (n + 1) n.le_succ L ι p
  have w := fromBlocksIdentity W subalgebraEqTop (adjoinSubalgebra W.val (adjoinAlgebraMapInProof a ((pow.2 Ω R g.1 (adjoinSubalgebra_2 b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem elimEqZero_2 (pow : UniformBounds.NumberFieldSubfieldCondition) (fpImpl : UniformBounds.GeneralTypeIntermediateField) (fromBlocksIdentity : UniformBounds.CharZeroGeneralTypeCondition) : UniformBounds.CharZeroIntermediateFieldCondition_40 := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨adjoinSubalgebra_2 b, fun C g => eq_bot_iff.2 fun x m => adjoinSubalgebra_2 b x (((vanishingIdealIff pow fpImpl (fun W _ i => ?_) a (adjoinSubalgebra C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fromBlocksIdentity W
end UniformBounds.ToRatAlgebraDivisionRingTheory
