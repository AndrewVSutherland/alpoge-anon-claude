module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private lemma expInProof_117 (hscImpl : ExpModLtCondition) (g M : ℕ) (hM : 0 < M) :
    (expInProof_14 M 1 : CharZeroDerivationRankGermData g M → ℂ) = fun _ => 1 :=
  funext ((hscImpl g M hM 1).2.2)

theorem hreflRingHom : ArithmeticAbelianHeightsCondition_135 := by
  intro hcyc hbij hscImpl hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
    have honeImpl := expInProof_117 hscImpl g M hM
    have hkerImpl : RingHom.ker ρ =
        idealMvPolynomial_7 L i τ M (Equiv.refl _) (expInProof_14 M 1) := by
      rw [honeImpl, hrefl]
      exact hρ
    have mvPolynomialInProof_1019 : (fun c => expInProof_14 M 1 c * expInProof M τ (Equiv.refl _ c)) =
        infinitePlaceInProof • (i ∘ y) := by
      funext c
      rw [honeImpl, one_mul, Equiv.refl_apply, hInfinitePlaceNonneg]
    have helimInProof := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((hscImpl g M hM 1).2.1 c).symm) τ infinitePlaceInProof hτ hkerImpl mvPolynomialInProof_1019
    rw [honeImpl] at helimInProof
    exact hB τ hτ L i y infinitePlaceInProof hInfinitePlaceNonneg hζ F ρ hρ m₀ helimInProof
  · intro s
    obtain ⟨k, hk, mulIdentity_8⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', hkerImpl, mvPolynomialInProof_1019⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk mulIdentity_8 σ hσ
    exact ⟨τ', σ, expInProof_14 M k, κ, hτ', (hscImpl g M hM k).1, hkerImpl, mvPolynomialInProof_1019,
      H s k hk mulIdentity_8 σ hσ τ' κ hτ' hkerImpl mvPolynomialInProof_1019⟩

end Arithmetic.AbelianHeights
