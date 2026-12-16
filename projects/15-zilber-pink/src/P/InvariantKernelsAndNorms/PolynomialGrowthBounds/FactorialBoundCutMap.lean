import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.EvalNeZero
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory.H
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
variable {D : Dt} {κ κ' : Type} {β β' : ℝ}
theorem factorialBoundCutMap : PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_133 → PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialFamCondition → PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_38 := fun evalIdentityGen factorialBound_4 D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨finsuppStrictBound, hValuePos_3⟩, h1⟩ := evalIdentityGen D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := factorialBound_4 η hValuePos_3 D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => W + (W + W ^ n ^ 2) ^ c₂ := .subringLinearMap <| show PbImpl _ from by pb
  obtain ⟨a₂, p2⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := .subringLinearMap <| show PbImpl _ from by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, finsuppStrictBound, fun D ι X t s hn b E M w B m0 maxLeMaxRightMap ⟨k, hk⟩ => ?_⟩
  have k1Impl : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k finsuppStrictBound
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have q1Impl := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 maxLeMaxRightMap
  obtain ⟨r, z, w', v, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := h2 D ι X t s hn b E _ _ _ w _ F (maxIdentity m0 maxLeMaxRightMap) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, z1Impl, ⟨fun i => arithmeticActionIff.1 (z2Impl.1 i), fun f h => z2Impl.2 f (arithmeticActionIff.2 h)⟩, powMemAddSubmonoid.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), finCasesExacts, fun l y u e x v0 z0 =>
      cardCondition_6 (connInProof l y (infLeInfFilterIdentityLe u (by omega)) e (impGcongrSubset x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this
end PureShimura.FixedLocusForms.ModCastBetaReduceTheory.H
