import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.TranscendenceBasisExistence.ExistsIsTranscendenceBasis
import P.TranscendenceValuations.ComputableDegreeBounds.IsIntegralGenBasis
import P.TranscendenceValuations.AlgebraicIndependenceCount.RestrictTotalDegreeMemRestrictTotalDegree
import P.TranscendenceValuations.AlgebraicIndependenceCount.NatDegreeNeEval
set_option autoImplicit false

noncomputable section
namespace UniformPoints.CompEquivIsTranscendenceBasisTheory_2.S
open GT
open MvPolynomial (aeval)
theorem uniformPoints_25 (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (eta : UniformBounds.ValuationSubringPolynomialCondition) : UniformPoints.S.GeneralTypeIsTranscendenceBasis := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp evalEqSuccAbove W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, zilberPinkConjectureEqToL, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds.IntermediateFieldCharZeroCondition k W) ∧ ∃ d ≠ (0 : L), ∀ g, Regular D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, isHomogeneousIdentity, constantCoeffEqAdd, toOverBaseChange, h⟩ := UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory.pull vEqZero (fun O o => UniformBounds.algebraMapInProof_160.isDiscreteValuationRingMembership O o _) ξ evalEqSuccAbove tb zilberPinkConjectureEqToL
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := UniformBounds.UnreachableTacticUnusedTacticTheory.powMemSpan_2 vEqZero uniformBounds isHomogeneousIdentity eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ constantCoeffEqAdd evalEqSuccAbove fun θ hθ => by
      obtain ⟨a, a1, e, sumLeMul⟩ := natDegreeNeEval isHomogeneousIdentity.tb constantCoeffEqAdd hθ δ
      have := uniformPoints_22 k L N δ X ξ cut gp evalEqSuccAbove (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) isHomogeneousIdentity.tb.1 sumLeMul
      exact ⟨R, fun z => sumLeMul (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ toOverBaseChange), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory.mvPolynomialEqX ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (ackBound rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, g0Impl, a, w, w1Impl, w2Impl, submoduleExpSym⟩ := totalDegreeEqAeval fg tb (va n k W z D fg UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory.aMemIntermediateField tb zilberPinkConjectureEqToL gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, w1Impl, w2Impl, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, b1Impl, b2Impl⟩ := h g a
  choose P p1 p2 using fun o => aevalEqSpan (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (submoduleExpSym o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 g0Impl)
  refine ⟨P, b, p1, b1Impl, b2Impl.trans_ne n0, fun o => ?_⟩
  rw [b2Impl, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end UniformPoints.CompEquivIsTranscendenceBasisTheory_2.S
