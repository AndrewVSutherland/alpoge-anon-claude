import P.ShafarevichVarieties.SmallHeightTwists.Szpiro
import P.ShafarevichVarieties.SmallHeightTwists.NatDegreeIdentity

noncomputable section

open MvPolynomial NumberField Module

namespace SmoothHypersurfaces

theorem valuationIdentityNumberFieldMap : CharZeroIntermediateFieldCondition_30 → MatrixMvPolynomialMatrixZeroLocus := fun st n d r d3 => by
  obtain ⟨S, s1, s2, s3Impl⟩ := hMaxEqBy_4.valuationIdentity_6 (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : finsuppAntidiagUniv n d → F), finrank ℚ F = r → 0 < N →
    AlgebraicNumbersFixedClassesPadic N (submoduleSubfieldZMod_3 y) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 → NumberFieldFinrankCondition_81 c N (submoduleSubfieldZMod_3 y)) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 r⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun K _ _ e N F inlInr_2 hF g => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : finsuppAntidiagUniv n d → K, submoduleSubfieldZMod_3 y = F := ⟨_, hMaxEqBy_4.natDegreeIdentity hF⟩
  obtain ⟨q, m, a, a'⟩ := s3Impl K y
  obtain ⟨L, _, _, _, γ, l, z⟩ := hc q m K N y e inlInr_2 g a a'
  have le := b ⟨q, m, rfl⟩
  have t : (1 : ℝ) ≤ N * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 inlInr_2) (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have w := mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg
  exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => ⟨(z α).1.imp fun _ h => ⟨h.1, h.2.1.trans w, h.2.2⟩, fun ι => ((z α).2 ι).trans w⟩⟩

end SmoothHypersurfaces
