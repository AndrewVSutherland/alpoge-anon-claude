import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.ThetaSeriesAnalysis.IsPrincipalMemIffGeneratorDvd

set_option autoImplicit false
namespace SiegelOptimalBounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GaussianRealDistCondition

theorem succIterateSuccApply_7 {R j s : ℕ} (h : Le j R s) (k : ℕ) : Le (j + 3 * k) R (casesZero^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.add Le.ackBound).pow Le.ackBound

theorem ackBoundLe {R N : ℕ} (hR : ContainsSpecialLinearImpl R) (hN : N ≤ R) : isPrincipalInProof N ≤ E 2 R := by
  have a : ∀ j, Le j R N := fun _ => Le.subInProof_2 hN
  have s : Le 4 R ((N + 4) * (2 * N + 9) + 1) :=
    ((((a 1).add Le.ackBound).mul ((Le.mul Le.ackBound (a 0)).add Le.ackBound)).add Le.ackBound)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * ((N * N + (N * N + 3)) * (N * N) + 1 + 1) := ⟨_, rfl⟩
  have k1Impl : Le 7 R k := hk ▸ Le.mul Le.ackBound ((((((a 1).mul (a 1)).add (((a 0).mul (a 0)).add Le.ackBound)).mul
    ((a 2).mul (a 2))).add Le.ackBound).add Le.ackBound)
  have K : Le (4 + 3 * k + 1) R (kkImpl N) := hk ▸ (succIterateSuccApply_7 s _).add Le.ackBound
  have c : Le (4 + 3 * k + 1 + 4) R (isPrincipalInProof N) := ((Le.pow Le.ackBound K).add (a _)).add ((K.add Le.ackBound).pow Le.ackBound)
  have k2Impl : Le 11 R (4 + 3 * k + 1 + 4) := ((Le.add Le.ackBound (Le.mul Le.ackBound k1Impl)).add Le.ackBound).add Le.ackBound
  exact ((c hR).trans (monotoneNatOfLeSuccAddBoundLe (integralBoundEqMin hR k2Impl.mono) R)).trans (succPowLePowRightLe _ (rBound 1 R))

end GaussianRealDistCondition

theorem cardToSubmodule : ContainsSpecialLinearCardCondition_20 := fun ι _ _ R hR hι => by
  refine ⟨GaussianRealDistCondition.isPrincipalInProof (Fintype.card ι), GaussianRealDistCondition.ackBoundLe hR hι, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := GaussianRealDistCondition.rangeEqIdeal 𝔫.toSubmodule δ _ U q x rfl ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end SiegelOptimalBounds
