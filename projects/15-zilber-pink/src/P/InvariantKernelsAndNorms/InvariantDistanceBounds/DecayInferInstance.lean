import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 200000
set_option pp.maxSteps 200
noncomputable section
namespace PureShimuraBounds.SizeBounds.ValuationAlgebraMapCondition
open SiegelModularVarieties.N
variable [Sc]
theorem traceEqCoeffGt (g : ℕ) : RelativeInequalityAt (subringInProof_5 g) (subringInProof_5 (polynomialIdentity g)) 9999 := by unfold polynomialIdentity; infer_instance
theorem varAtlas (g : ℕ) : RelativeInequalityAt (subringInProof_5 g) (subringInProof_5 (SiegelOptimalBounds.subMembership g)) (mvPolynomialInProof_3 1) := by
  have b : RelativeInequalityAt (subringInProof_5 g) (subringInProof_5 (g + 99)) 99 := inferInstance
  have : RelativeInequalityAt (subringInProof_5 g) (subringInProof_5 (ack 5 (g + 99))) 100 := ⟨fun R s => (ack_le_ack (by omega) (b.le R s)).trans ((Sc.le _).trans_eq (addIdentity_45 1 99 R).symm)⟩
  unfold SiegelOptimalBounds.subMembership
  generalize ack 5 (g + 99) = x at this
  infer_instance
theorem relativeInequalityAtSubring_4 (g n : ℕ) : RelativeInequalityAt ((subringInProof_5 g).depGt (subringInProof_5 n)) (subringInProof_5 (relInProof_3 g n)) (mvPolynomialInProof_3 1) := by
  have r := traceEqCoeffGt g
  unfold relInProof_3 polynomialIdentityFactorial_2 xLeJ submonoidEnd_5 polynomialIdentityFactorial tsumLeOfSumLe_2 tsumLeOfSumLe
  generalize polynomialIdentity g = x at r
  infer_instance
theorem polynomialIdentity (h : ArithmeticActionPolynomialIdentity) : SubmoduleIsHomogeneousCondition := fun g => .up (.intro (1 / SiegelModularVarieties.N.polynomialIdentity g : ℝ) (b := ⟨fun R s => show |(1 / (SiegelModularVarieties.N.polynomialIdentity g : ℝ))⁻¹| ≤ _ by
  rw [one_div, inv_inv, Nat.abs_cast]; exact Nat.cast_le.2 ((traceEqCoeffGt g).le R s)⟩)
    ⟨one_div_pos.2 (Nat.cast_pos.2 (polynomialIdentityPos g)), fun τ m => ((h g).1 τ m).imp fun _ => (h g).2 _⟩)
theorem algebraMapIdentity (h : BaseUnivFilterCondition) : SubringBaseCondition := fun g c c0 => by
  have n0 : 0 < ⌈c⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 c0)
  have l : (1 : ℝ) / ⌈c⁻¹⌉₊ ≤ c := (one_div _).trans_le (inv_le_of_inv_le₀ c0 (Nat.le_ceil _))
  refine .intro (relInProof_3 g ⌈c⁻¹⌉₊) (b := ⟨fun R s => (relativeInequalityAtSubring_4 g _).le R ⟨s.1, Nat.ceil_le.2 ((le_abs_self _).trans s.2)⟩⟩) ⟨valuePos_71 _ _, fun M m d => ?_⟩
  obtain ⟨a, b, -⟩ := h g _ M n0 m d
  exact ⟨a, _, { b with decay := b.decay.imp fun _ => .imp fun _ => .imp_right fun k τ r => k τ ⟨r.1, fun i => l.trans (r.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (r.2.2.1 i j), fun v => (mul_le_mul_of_nonneg_right l
      (Finset.sum_nonneg fun i _ => mul_nonneg (c0.le.trans (r.2.1 i)) (sq_nonneg _))).trans (r.2.2.2.1 v), r.2.2.2.2⟩ }⟩
variable (h : MatrixNatCastNatAbsTheory.SubMembershipValuationCondition_2)
include h
theorem generalTypeLeAdjoin : FromBlocksUCondition := fun g => .intro _ (b := varAtlas g) ⟨Nat.factorial_pos _, fun M m d => (h g M m d).1.overSpec⟩
theorem maxIdentity : EtaleCoordinatesIsOpenCondition := fun g => .intro _ (b := varAtlas g) ⟨Nat.factorial_pos _, fun M m d => ⟨_, (h g M m d).1.maxIdentity⟩⟩
theorem ht : AffineHeightInlIdentityCondition := fun g => .intro _ (b := varAtlas g) ⟨Nat.factorial_pos _, fun M m d => .up (j := 90) (.intro (SiegelOptimalBounds.E 90 M)
  (b := ⟨fun _ s => (PureShimuraBounds.H.ackLtAckRightLe 90 M).trans ((powBoundInProof_5 90 M).trans (monotoneInProof_5 le_rfl s.2))⟩) (h g M m d).2)⟩
end PureShimuraBounds.SizeBounds.ValuationAlgebraMapCondition
