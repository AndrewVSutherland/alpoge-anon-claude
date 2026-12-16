import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix

def BijOnCondition_2 {g M : ℕ} (T : Finset (toLexInProof g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : toLexInProof g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (toLexInProof g M)) {e | ∀ i, e i < 2}

open Classical in
def univFilter_2 (g M : ℕ) : Finset (Finset (toLexInProof g M)) := Finset.univ.filter BijOnCondition_2

theorem univFilterIff {g M : ℕ} {T : Finset (toLexInProof g M)} : T ∈ univFilter_2 g M ↔ BijOnCondition_2 T := by simp [univFilter_2]

def BaseUnivFilterCondition_2 : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData fun M => 4 ∣ M ∧ Base g M c (univFilter_2 g M)

def UnivFilterCondition_7 : Prop := ∀ g, PrimesPminLogPminData fun M => MatrixZModCondition g M (univFilter_2 g M)

def FromBlocksCondition : Prop := ∀ g, PrimesPminLogPminData fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ pNeEval g, ∃ τ' ∈ pNeEval g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : idealMvPowerSeries_2 g → ℤ, σ (polynomialMvPolynomial τ fun i => (y i : ℚ) / L) =
      κ * polynomialMvPolynomial τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : matrixSymplecticGroup g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem bijOnInProof_4 (h : BaseUnivFilterCondition_2) : SubringBaseCondition := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem bijOnInProof_3 (hB : BaseUnivFilterCondition_2) (hR : SubmoduleIsHomogeneousCondition) (hA : submoduleMatrix_10) : UnivFilterCondition_7 := by
  intro g
  obtain ⟨c, hc, hred⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, logInProof_154⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, hred, logInProof_154, (hM M m d).2⟩⟩

end SiegelModularVarieties
