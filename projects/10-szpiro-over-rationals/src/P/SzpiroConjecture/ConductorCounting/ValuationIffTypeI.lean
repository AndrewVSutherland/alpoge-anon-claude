module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

variable {p : ℕ} [Fact p.Prime]

private lemma powIffValuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma valuationIff_92 {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← powIffValuation hx, pow_one]

theorem valuationIffTypeI : CorollariesConductorCountCondition_7 := by
  intro hAdd onePointOnePoint logHeightInProof_16 p _ hp W κ hΔ hW
  have hdvd := powIffValuation hΔ
  have hDvdTransIdentity := valuationIff_92 hΔ
  match κ, hW with
  | .typeI n, ⟨hn, hn', hc⟩ =>
    have hvImpl : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [hDvdTransIdentity] at h
      simp only [KodairaSymbol.componentCountImpl]
      omega
    · rw [hDvdTransIdentity] at h
      simp only [KodairaSymbol.componentCountImpl]
      omega
    · rw [hDvdTransIdentity] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .typeIStar (n + 1), ⟨hOrdNonneg, hComputableIdentity_4⟩ =>
    obtain ⟨hc₄, hvImpl⟩ := onePointOnePoint p hp W (n + 1) (by omega) hΔ hOrdNonneg hComputableIdentity_4
    have h3 := (logHeightInProof_16 p W (n + 1) (by omega) hOrdNonneg).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [hDvdTransIdentity] at h
      omega
    · simp only [KodairaSymbol.componentCountImpl]
      omega
  | .typeIStar 0, hW => ?_
  | .typeII, hW => ?_
  | .typeIII, hW => ?_
  | .typeIV, hW => ?_
  | .typeIVStar, hW => ?_
  | .typeIIIStar, hW => ?_
  | .typeIIStar, hW => ?_
  all_goals
    obtain ⟨hc₄, hvImpl⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [KodairaSymbol.componentCountImpl] at hvImpl ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [hDvdTransIdentity] at h
      omega

end Corollaries.ConductorCount
