import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition
import P.TranscendenceValuations.TranscendenceBasisValuations.PowMemPowLeibniz

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ForallMemRangeFinParamTheory
open Submodule Set InvZeroIsEmptyIffIsAlgebraicTheory
theorem uniformBounds_19 : UniformBounds.RangeAdjoinCondition := by
  intro Ω R _ _ _ _ M x θ valueNeZero_6 x1 top τ _ δ V ρ hδ fg
  have o : 1 ∈ aevalIdentity_2 Ω x := subset_span x1
  obtain ⟨c, d, d0, d1, h⟩ := specialisesElim x rfl o top valueNeZero_6 δ hδ fg
  refine ⟨3 * c * ρ, d ^ (3 * (ρ - 0)), pow_ne_zero _ d0, fun l => ⟨fun i => (aevalIdentity_2 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ l * d ^ (3 * (ρ - i)))), ?_, ?_, 1, oneMemPow o _, mul_one _⟩⟩
  · rintro i hi v hvImpl _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h l (3 * (ρ - (i + 1))) (3 * c * i) v hvImpl u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ l)) (finsuppAntidiagIffDegree o (ofRealIdentity_4 (pm d1 (3 * (i + t - i))) hu) (j := 3 * c * (i + t)) (by rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring)))
    rw [← mul_assoc] at this
    exact this
end UniformBounds.ForallMemRangeFinParamTheory
