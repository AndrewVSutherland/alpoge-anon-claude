import P.InvariantKernelsAndNorms.RootOfUnityAverages.BijectiveIdentity
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MatrixSubringNum
import P.InvariantKernelsAndNorms.FundamentalDomains.LeReflLeRfl
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe4
import P.InvariantKernelsAndNorms.FundamentalDomains.ForallImpSynthInstance
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition MeasureTheory RealInnerProductSpace
open W (subgroupInProof_4 matrixInProof_6 aevalIff_2 submoduleResidueField SecNilIsNilpotentSecData)
open SiegelModularVarieties.IntegralClosureBounds.hMap_9 (PbImpl)
open H.SubringClassBasTheory (fMembership_5)
theorem cutMatrixSubring (kroneckerMapEqTrace : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (num : MvPolynomialTopCondition_10) (fromBlocksEqZero : MvPolynomialTopCondition_8) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (tr : FlipClosedCondition) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (denseInProof_3 : SubmoduleMeasureCondition)
    (derivationCondition_2 : DerivationCondition) (integralIdentity : MvPolynomialTopCondition_125) (cenImpl : MvPolynomialTopCondition_54) : MvPolynomialTopCondition_73 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, fullEqSingle, y0Impl⟩ := cut.existsMvPolynomialIdeal
  obtain ⟨r, hr, mulLeAck_2, Z₀, T₀, hz⟩ := matrixGtPrime fullEqSingle
  obtain ⟨c3Impl, toAffinePoint⟩ := matrixSubring_26 T₀ hz
  obtain ⟨d, polynomialMvPolynomial⟩ := FixedLocusForms.Bc.matrixSubring_24 num cenImpl s₀ y0Impl n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, fromBlocksEqZero⟩ := fromBlocksEqZero n
  obtain ⟨ofNatCond, integralIdentity⟩ := integralIdentity n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := powBoundInProof_554 n r d c1 c2 c3Impl ofNatCond
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh idealInProof_2 => ?_⟩
  obtain ⟨Z', ν, T, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := toAffinePoint D ι X b
  replace polynomialMvPolynomial := polynomialMvPolynomial D ι X sp le b
  replace fromBlocksEqZero := fromBlocksEqZero D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := integralIdentity D X le sp b.2.2.2.2.1
  have hu := fun α => matrixMemSubgroup_2 (r := r) (α := α) (by omega) fun α q => withLpEqStar D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize aevalIff_2 ι y₀ = y at polynomialMvPolynomial idealInProof_2 ⊢
  have hy := polynomialMvPolynomial.1
  have nn : ∀ v, 0 ≤ instValuationSubringMax D y v := fun v => (yMemPts hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + ofNatCond) ^ c1 * E + 1) * (1 + ofNatCond) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ ofNatCond = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, derivLogDeriv D x' x ≤ ofNatCond ^ 2 → ∀ v, 0 ≤ instValuationSubringMax D x' v → instValuationSubringMax D x v ≤ ((1 + ofNatCond) ^ c1 : ℕ) ^ 2 * instValuationSubringMax D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg ofNatCond, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have morSubalgebraEndGt : ∀ (Z' : ℕ) x, SecNilIsNilpotentSecData D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.subMembership 3, γ ≠ 1 →
      1 ≤ W * derivLogDeriv D x (arithmeticAction γ x) := fun Z' x a l γ m n => (((fromBlocksEqZero Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((yMemPts a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, a4Impl⟩ := normLeMatrix (inlSubgroup fractionRingAlgebraMap l2Impl) denseInProof_3 derivationCondition_2 sp mulLeAck_2 T n1 n2Impl toNNRealSubmodule hu hy ⟨h, hh⟩ (c := ofNatCond) (V := (X + Z + 2) ^ ofNatCond)
    (R := (1 + ofNatCond) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (subgroupEquiv_2 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((kroneckerMapEqTrace D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [arithmeticActionIdentity_68] at this
        exact this (nn v)
      exact (MonodromyBounds.PbImpl.arithmeticActionIdentity_25 (subgroupEquiv_2 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ morSubalgebraEndGt _ y polynomialMvPolynomial (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ morSubalgebraEndGt Z _ idealInProof_2 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨subsemiringDep_8 a1, hu α a1, (posLogInProof a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ c3Impl) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ c3Impl ≤ (4 * Y) ^ (c3Impl * 4) * (X + Z + 2) ^ c3Impl := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((powBoundInProof_3 g _ a2).trans (by exact_mod_cast this)) 1
  have E1Impl : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have SubalgebraAddBoundMatrixIdentityData : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (a4Impl v) SubalgebraAddBoundMatrixIdentityData).trans (mul_assoc _ _ (instValuationSubringMax D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end PureShimura.InvariantKernel.M
