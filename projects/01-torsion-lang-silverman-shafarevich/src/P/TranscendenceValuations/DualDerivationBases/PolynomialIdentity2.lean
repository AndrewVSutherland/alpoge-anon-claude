import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.DualDerivationBases.RepSec
set_option autoImplicit false

namespace UniformBoundedness.KillingFormToSubmoduleCondition
open MvPolynomial Filter ValuationHeightToolkit FunctionFieldHeights

theorem existsMvPolynomialIdeal (σ : UltrafilterTendstoAtTopRepData) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, MvPolynomialIsHomogeneousMemRepData AlgebraicClosureCarrier M δ e (n i)) :
    Nonempty (CardSubMembershipCondition σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7, ackBound_5, valuationBoundContainsSpecialLe, b, c⟩ := UltrafilterRepSecRepData.existsMvPolynomialIdeal (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.aIdentity_12, fun _ _ => Germ.coe_eq⟩ two n hn A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, a4Impl, ackBound_2, ackBound_3, fun x h => a7 x fun P p => h p⟩, κ, ackBound_5, valuationBoundContainsSpecialLe, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem polynomialIdentity : SubmoduleIsHomogeneousCondition := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | f.IsPreperiodicPt x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    exact ⟨(Finset.range (d + 1)).sup B, fun K _ _ f l => (hB _ K _ inferInstance f rfl).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))))⟩
  obtain ⟨M, hM⟩ := existsNumberFieldMvPolynomial (k := AlgebraicClosureCarrier) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    existsMvPolynomialIdeal _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      exact hM δ n K f.F f.hom f.no_common_zero a b)⟩

end UniformBoundedness.KillingFormToSubmoduleCondition
