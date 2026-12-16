module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4.FramesImpl
open Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem isAlgebraicIntermediateField {τ L : Type} [Field L] [CharZero L] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : L} (hx : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hH0⟩ := hx
  have hn : ¬AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hH0
  rw [hy.option_iff_transcendental] at hn
  exact IntermediateField.isAlgebraic_adjoin_iff.2 (not_not.1 hn)

private theorem valueEqZero_825 {τ L M : Type} [Field L] [CharZero L] [Field M] [CharZero M] [Algebra L M] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (D : Derivation ℚ L M) (hD : ∀ i, D (y i) = 0) {g : ℕ} {x : L}
    (hx : AlgOfSize g y x) : D x = 0 :=
  FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (by rintro _ ⟨i, rfl⟩; exact hD i) (isAlgebraicIntermediateField hy hx)

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.DerivDerivationVolumeMinorData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} {g : ℕ}

theorem cardIdentity_103 (hΦ : Φ.GenCardCondition g c U T) : Φ.n = T.card := by
  classical
  obtain ⟨hgen, -, -, -, hvImpl, hc, hξ⟩ := hΦ
  have hinj : ∀ D : Derivation k K K, (∀ t : T, D (ξ t) = 0) → D = 0 := by
    intro D hD
    have hSupportEqBy_9 : ∀ l, D (ξ l) = 0 := fun l =>
      valueEqZero_825 (M := K) hvImpl (D.restrictScalars ℚ) (by
        rintro (j | t)
        · exact D.map_algebraMap (c j)
        · exact hD t) (hξ l).1
    ext x
    have hx : x ∈ IntermediateField.adjoin k (Set.range ξ) := Φ.adjoin ▸ IntermediateField.mem_top
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (by rintro _ ⟨l, rfl⟩; exact hSupportEqBy_9 l)
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range ξ)))
  have hSpanGtWithLp : ∀ t : T, ∃ D : Derivation k K K, ∀ s : T, D (ξ s) = if s = t then 1 else 0 := by
    intro t
    obtain ⟨δ, hδ⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := ℚ) (C := K) (K := K) hvImpl
      fun a => if a = Sum.inr t then 1 else 0
    have hU : ∀ j : U, (δ.compAlgebraMap k) (c j) = 0 := fun j => by
      simpa [depInProof_14, Derivation.compAlgebraMap_apply] using hδ (Sum.inl j)
    have hcU : AlgebraicIndependent ℚ fun j : U => c j :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k K) (hvImpl.comp Sum.inl Sum.inl_injective)
    have hallImpl : ∀ j, (δ.compAlgebraMap k) (c j) = 0 := fun j => valueEqZero_825 (M := K) hcU _ hU (hc j)
    obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := k) (K := K) δ fun f => by
      have hf : f ∈ gen c := hgen ▸ IntermediateField.mem_top
      simpa [Derivation.compAlgebraMap_apply] using FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34
        (δ.compAlgebraMap k) (by rintro _ ⟨j, rfl⟩; exact hallImpl j) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
    refine ⟨D, fun s => ?_⟩
    rw [hD]
    simpa [depInProof_14] using hδ (Sum.inr s)
  choose δ hδ using hSpanGtWithLp
  let φ : Derivation k K K →ₗ[K] (T → K) :=
    { toFun := fun D t => D (ξ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun D hD => hinj D fun t => congrFun hD t
  have hli : LinearIndependent K δ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha t
    have h := congrArg (fun D : Derivation k K K => D (ξ t)) ha
    simpa [Finset.sum_apply, hδ] using h
  have : Module.Finite K (Derivation k K K) := Module.Finite.of_basis Φ.D
  have hn : finrank K (Derivation k K K) = Φ.n := by simpa using finrank_eq_card_basis Φ.D
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  have hgeImpl := hli.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle hgeImpl
  omega

end Corollaries.LogCotangent.GCondition_4.FramesImpl
