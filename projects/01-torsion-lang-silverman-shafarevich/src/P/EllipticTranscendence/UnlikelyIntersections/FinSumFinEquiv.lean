import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.Std

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.S

theorem kLeMul_2 (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem finSumFinEquivInProof_2 : UnlikelyIntersections.S.MvPowerSeriesCondition := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frameInProof_107 _ _ _ _ _ _ _ hAddIdentity_174 frameInProof_116 frameInProof_110 frameInProof_12 hPowBound_77 hsnInProof
    C F _ _ _ _ _ D hD ι _ _ t P Q R hDt hQR isDedekindDomainHeightOneSpectrum_8
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ setTrdeg C (Set.range t) + setTrdeg C (Set.range (jInvariant Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, DsImpl, aevalSubalgebraCoe_3, hrk, ht, hx⟩ :=
      frameInProof_107 C F D hD ι t P Q R hDt hQR isDedekindDomainHeightOneSpectrum_8
    have hUnivIdentity_22 : setTrdeg C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      kLeMul_2 _ _ _ _ h1 hrk
    have hspanImpl := hAddIdentity_174 C K ι t' l s r DsImpl aevalSubalgebraCoe_3
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      hPowBound_77 C ι (submoduleInProof_34 C t' l s r) (frameInProof_116 C K ι t' l s r DsImpl aevalSubalgebraCoe_3) (frameInProof_110 C K ι t' l s r DsImpl aevalSubalgebraCoe_3 hUnivIdentity_22)
        (frameInProof_12 C K ι t' l s r DsImpl aevalSubalgebraCoe_3 hspanImpl)
    obtain ⟨hMulEqBy_66, hMulEqNatural⟩ := hsnInProof C K ι t' l s r DsImpl aevalSubalgebraCoe_3 hspanImpl i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans hMulEqNatural⟩
    rw [← ht i k]
    exact hMulEqBy_66

end UnlikelyIntersections.S
