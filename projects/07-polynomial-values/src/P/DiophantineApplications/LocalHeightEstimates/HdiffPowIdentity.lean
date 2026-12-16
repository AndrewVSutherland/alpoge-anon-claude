module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField

private lemma powIdentity_730 {M : Type} [DecidableEq M] [Fintype M] (μ : M → ℝ) (i : M) (j : ℕ) :
    ∏ k, μ k ^ (Pi.single i (j : ℤ) : M → ℤ) k = μ i ^ j := by
  rw [Fintype.prod_eq_single i (fun k hk => by simp [hk])]
  simp

private lemma valueLePow_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hV : DerivationValuationCondition) (D : Derivation F K K) (O : pointsImpl F K) (w : AbsoluteValue F ℝ) (f : K)
    (L : ℕ) (μ ν : ℝ) (hμ : 0 < μ) (hν : 1 ≤ ν) (h0 : w (valueImpl O f) ≤ ν)
    (hr : ∀ m < L, D^[m] f ≠ 0 →
      valueImpl O (D^[m] f) ≠ 0 ∧ w (valueImpl O (D^[m + 1] f) / valueImpl O (D^[m] f)) ≤ μ) :
    ∀ j ≤ L, w (valueImpl O (D^[j] f)) ≤ μ ^ j * ν := by
  have hzeroImpl : valueImpl O (0 : K) = 0 := by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ m ih =>
    have hm : m < L := hj
    have hHdiff := ih hm.le
    by_cases hf : D^[m] f = 0
    · have : D^[m + 1] f = 0 := by
        rw [Function.iterate_succ_apply', hf, map_zero]
      rw [this, hzeroImpl, map_zero]
      positivity
    · obtain ⟨hNeInProof, hle⟩ := hr m hm hf
      have hw : w (valueImpl O (D^[m] f)) ≠ 0 := by simpa using hNeInProof
      have hpos : 0 < w (valueImpl O (D^[m] f)) := lt_of_le_of_ne (by positivity) (Ne.symm hw)
      rw [map_div₀, div_le_iff₀ hpos] at hle
      calc w (valueImpl O (D^[m + 1] f)) ≤ μ * w (valueImpl O (D^[m] f)) := hle
        _ ≤ μ * (μ ^ m * ν) := by gcongr
        _ = μ ^ (m + 1) * ν := by ring

theorem hdiffPowIdentity : NumberFieldCardCarrierCondition_8 := by
  intro hV F K _ _ _ _ 𝓑 q M _ _ x Γ L S w μ ν θ hμ hν hθ hS _ hΓ hdiff
  refine ⟨fun i f hf => ⟨(hΓ i f hf).1, fun j hj => ?_⟩, fun i c hc => ?_⟩
  · rw [hS]
    obtain ⟨_, h0, hr⟩ := hΓ i f hf
    have := valueLePow_2 hV 𝓑.D (x i) w f L (μ i) ν (hμ i) hν h0 hr j hj
    rw [powIdentity_730]
    simpa using this
  · obtain ⟨hNeInProof, hle⟩ := hdiff i c hc
    refine ⟨hNeInProof, ?_⟩
    rw [hS]
    have h1 : ∏ k, μ k ^ (Pi.single i ((1 : ℕ) : ℤ) : M → ℤ) k = μ i ^ 1 := powIdentity_730 μ i 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    simpa using hle

end Corollaries.Curves
