import P.PureShimuraBounds.EffectiveWitnesses.SubringConditionMvPolynomial
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ComapSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.TotalDegreeOneMemRangeSuccIffTheory
open Matrix PureShimura PureShimura.PadicFrobenius PureShimura.ChevalleyGroups PureShimura.L
open PureShimura.Lie (IsUnitCondition)

theorem idealInclusion (topEquivFin : IntegralBoundCenCondition) {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : Std H) : ∃ f : FlipCondition n ℂ → Fin n → Fin n,
    ∀ g g', IsUnitCondition H.L g → IsUnitCondition H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := topEquivFin n l H σ
  obtain ⟨c1, -, h1⟩ := σ.existsIsUnitFactorial
  obtain ⟨c2, h2⟩ := ringHomEqP (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : FlipCondition n ℂ, ∃ f : Fin n → Fin n, IsUnitCondition H.L g → ∃ (w : Decompositions.diagonalFMembershipDiagonal l) (s s' : FlipCondition n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      SubMatrixRelEqCases H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (IsUnitCondition H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, w1Impl, s, s', s1, s2⟩ := γ.subalgebraEndStep δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using w1Impl.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.wIdentity_14 fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := SubMatrixRelEqCases.toPIdentity δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, b1Impl, b2Impl, -⟩ := γ.mulEqOne r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r b1Impl)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, b2Impl])] at this
theorem idealInclusionFactorial (topEquivFin : IntegralBoundCenCondition) : SubalgebraStdCondition_6 := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := idealInclusion topEquivFin σ
  obtain ⟨_, -, nb, -⟩ := topEquivFin n l H σ
  refine ⟨(n ^ n).factorial, ValInvImpTheory.up (ValInvImpTheory.traceEqZero b (ValInvImpTheory.finrankEqSubmodule (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have finrankEqSubmodule : ∀ i, IsUnitCondition H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ submonoidDepCondition) fun i a => (pow_succ g i).symm ▸ MvPolynomialIsHomogeneousCondition.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (finrankEqSubmodule _) (finrankEqSubmodule _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (finrankEqSubmodule i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end PureShimuraBounds.EffectiveWitnesses.TotalDegreeOneMemRangeSuccIffTheory
