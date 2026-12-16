import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace closedCondition_16

theorem isAlgebraicFiniteDimensional (κ E : Type) [Field κ] [PerfectField κ] [Field E] [Algebra κ E]
    (hE : Finite (E →ₐ[κ] AlgebraicClosure E)) :
    Algebra.IsAlgebraic κ E ∧ FiniteDimensional κ E := by
  have halg : Algebra.IsAlgebraic κ E := by
    by_contra hna
    have : Algebra.Transcendental κ E := Algebra.transcendental_iff_not_isAlgebraic.mpr hna
    have : Finite (Field.Emb κ E) := hE
    exact not_finite (Field.Emb κ E)
  refine ⟨halg, ?_⟩
  have : Finite (Field.Emb κ E) := hE
  have : Nonempty (Field.Emb κ E) := ⟨IsScalarTower.toAlgHom κ E (AlgebraicClosure E)⟩
  have hN : Field.finSepDegree κ E ≠ 0 := by
    unfold Field.finSepDegree
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hrank : Module.rank κ E ≤ (Field.finSepDegree κ E : Cardinal) := by
    refine rank_le fun s hs => ?_
    let L := IntermediateField.adjoin κ (s : Set E)
    have : FiniteDimensional κ L :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have htow := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic κ L E
    have hLE : Field.finSepDegree κ L ≤ Field.finSepDegree κ E := by
      rw [← htow]
      have h1 : Field.finSepDegree L E ≠ 0 := by
        intro h0; rw [h0, mul_zero] at htow; exact hN htow.symm
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h1)
    rw [Field.finSepDegree_eq_finrank_of_isSeparable] at hLE
    let v : s → L := fun i => ⟨i, IntermediateField.subset_adjoin κ _ i.2⟩
    have hvImpl : LinearIndependent κ v := by
      apply LinearIndependent.of_comp (L.val.toLinearMap)
      exact hs
    have := hvImpl.fintype_card_le_finrank
    simp only [Fintype.card_coe] at this
    omega
  exact Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0))

end closedCondition_16

theorem closedCondition_16 : ClosedCondition_8 := by
  intro κ Y _ _ k _ _ ν hcard h hli
  have hFinrankEqNatDegree : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω], Finite (Σ y, k y →ₐ[κ] Ω) := by
    intro Ω _ _
    by_contra hn
    rw [not_finite_iff_infinite] at hn
    have := hcard Ω
    rw [ENat.card_eq_top_of_infinite] at this
    exact absurd this (by simp)
  have hy : ∀ y, Algebra.IsAlgebraic κ (k y) ∧ FiniteDimensional κ (k y) := fun y =>
    closedCondition_16.isAlgebraicFiniteDimensional κ (k y)
      (@Finite.of_injective _ _ (hFinrankEqNatDegree (AlgebraicClosure (k y)))
        (fun f => (⟨y, f⟩ : Σ y', k y' →ₐ[κ] AlgebraicClosure (k y)))
        fun _ _ hab => by simpa using hab)
  have : ∀ y, Algebra.IsAlgebraic κ (k y) := fun y => (hy y).1
  have : ∀ y, FiniteDimensional κ (k y) := fun y => (hy y).2
  let Ω := AlgebraicClosure κ
  have hS : Finite (Σ y, k y →ₐ[κ] Ω) := hFinrankEqNatDegree Ω
  have : Finite Y := Finite.of_surjective (fun p : (Σ y, k y →ₐ[κ] Ω) => p.1) fun y =>
    ⟨⟨y, IsAlgClosed.lift⟩, rfl⟩
  let : Fintype Y := Fintype.ofFinite Y
  have hcardS : Nat.card (Σ y, k y →ₐ[κ] Ω) = ∑ y, Module.finrank κ (k y) := by
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact AlgHom.natCard_of_splits κ (k y) Ω (fun _ => IsAlgClosed.splits _)
  have hle := hcard Ω
  rw [ENat.card_eq_coe_natCard, hcardS] at hle
  have h2 := hli.fintype_card_le_finrank
  rw [Module.finrank_pi_fintype, Fintype.card_fin] at h2
  have h3 : (∑ y, Module.finrank κ (k y) : ℕ) ≤ ν := by exact_mod_cast hle
  omega

end Arithmetic.Parshin.Scheme
