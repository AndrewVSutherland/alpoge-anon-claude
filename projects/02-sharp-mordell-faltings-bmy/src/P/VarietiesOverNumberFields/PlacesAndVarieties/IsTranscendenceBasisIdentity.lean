module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IsTranscendenceBasisIff

@[expose] public section
namespace Arithmetic.CompleteVarieties.LiftCondition_24

private def derivationInProof_2 {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem linearIndependentInProof_2 {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (derivationInProof_2 (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [derivationInProof_2, hD] using h
  · intro j _ hji
    simp [derivationInProof_2, hD, hji]
  · intro h'
    exact absurd hi h'

theorem isTranscendenceBasisIdentity {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : Arithmetic.V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, aevalEqPolynomial c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, hbalanced⟩ := hD K ⊥ T (↑) ((isTranscendenceBasisIff _).mpr hT)
  have hlinImpl : LinearIndependent K D := linearIndependentInProof_2 (x := (↑)) hbalanced
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (hlinImpl.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have hMulBound_29 : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs tendstoAtTop_25 => ?_⟩
    rw [hrange] at tendstoAtTop_25 ⊢
    simpa using hT.2 s hs (by simpa using tendstoAtTop_25)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((isTranscendenceBasisIff _).mpr hMulBound_29)
  refine ⟨hMulBound_29, basisOfLinearIndependentOfCardEqFinrank' E (linearIndependentInProof_2 hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end Arithmetic.CompleteVarieties.LiftCondition_24
