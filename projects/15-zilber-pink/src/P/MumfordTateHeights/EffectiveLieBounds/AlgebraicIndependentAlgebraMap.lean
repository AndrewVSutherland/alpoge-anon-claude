import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.hPowIdentity_8
open Matrix SiegelModularVarieties.GaloisOrbitLemmas
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : LtImpl g → F}

lemma inlInrAbel {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : LtImpl g → R} (S : EvenAevalIdentityValuationData (2 * l) ζ u) (C : matrixSymplecticGroup g ℤ) (a : LtImpl g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * aevalIdentity_2 (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, matrixIdentity_160 S, aevalIdentityIdentity_9]; congr 2; ring

lemma algebraicIndependentAlgebraMap_2 (L : ℕ) (hL : Odd L) (S : EvenAevalIdentityValuationData (2 * L) ζ u) (H : subgroupInProof_19 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : SubgroupCondition L ζ) (G : ValuationCondition v L u) {A : matrixSymplecticGroup g ℤ} (hA : submonoidInProof_3 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have hLNonneg : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : CoreCondition 32 A 1 generalizing A
  · have c := coreCondition_19 (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : CoreCondition 32 (1 : matrixSymplecticGroup g ℤ) 1 := fun i j => by simp
  have c := isCoprimePowRight hL one h1 (evalBoundInProof_3 v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := matrixIff.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * aevalIdentity_2 (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (valuationCondition_2 v S H hLNonneg h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, inlInrAbel S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      mulOneMatrixIdentityEq S (b := 32 * L * aevalIdentity_2 (-C *ᵥ a) a)
        (2 * (aevalIdentity_2 (-C *ᵥ a) m + aevalIdentity_2 (-C *ᵥ m) a + 2 * L * aevalIdentity_2 (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_9, aevalIdentityIdentity_13]; ring)] at this
    exact this
  have mvPolynomialInProof : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨mvPolynomialInProof, fun a => ?_⟩
  rw [eA, inlInrAbel S, oneIdentity_17 v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← mulEqPow_5 S, ← powEqOne_7 S (aevalIdentity_2 (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, oneIdentity_31 v S (by omega), mul_one])

end SiegelModularVarieties.hPowIdentity_8
