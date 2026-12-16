import P.SpecialClosureComplexity.AdicGaloisRepresentations.Inj
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition
import P.SpecialClosureComplexity.AdicRootDecompositions.Submonoid
import P.SpecialClosureComplexity.AdicRootDecompositions.OfLinearEquivMemMapEquiv

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.matrixPowerSeries
open Matrix
open L (mulVecDotProductEq detNeZero mvPolynomialIdentity_4 ofRealPosDef)
open LT (linearMapCompLeft unfoldIfNeg algebraMapIdentity_14 algebraMapMapMulVecEq powIdentity_23 coeffReverseNe)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 mvPolynomialMemProdGt traceIdentityMulAssocEq countableLeIntermediateField)
open SpecialClosureComplexity (aevalIdentity_2 KeepKeepData MatrixOverCondition EvalElimCondition)
open SpecialClosureComplexity.R (subalgebraValuationSubring SubringCoeffCondition colIdentity lamNeZero_2 integralBoundIff_2 integralBoundAevalIdentity mulIff_9 submoduleLeW uLeAevalIdentity matrixMemIntegralBound integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94 integralBoundMembership_2 mulVecDotProduct)
open InvariantKernel (matrixInProof_8)
section
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {e : FlipCondition n ℂ} {e' : FlipCondition n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
end
variable {D D' : Dt} {U : CoeffConstantZeroCondition D.n} {U' : CoeffConstantZeroCondition D'.n} {β : SpecialClosureComplexity.submoduleInProof_31 D D'} {e : FlipCondition D.n ℂ} {e' : FlipCondition D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
variable (t : KeepKeepData ψ U U' β e e')
include t
omit t
theorem subalgebraIdentity_37 (D : Dt) : ∃ y : Fin D.n × Fin D.n → FlipCondition D.n ℤ, (∀ j a b, |y j a b| ≤ ((D.n * D.n).factorial *
    (D.n * (D.n * D.n) * ((PureShimuraBounds.X.comapIffValuation_2 D + PureShimuraBounds.X.comapIffValuation_2 D) * (PureShimuraBounds.X.comapIffValuation_2 D + PureShimuraBounds.X.comapIffValuation_2 D)) + 1) ^ (D.n * D.n) : ℕ)) ∧
    Submodule.span ℚ (Set.range fun j => (y j).map ((↑) : ℤ → ℚ)) = Subalgebra.toSubmodule (prodGt D.L ℚ) :=
  (PureShimuraBounds.X.cenImpl D.L.c (addBound_15 D)).imp fun _ h => ⟨h.1, Submodule.ext fun ω => (h.2 ω).trans (mvPolynomialIff_2.trans NormNatCastEqOneIffPadicTheory.mulIffCast).symm⟩
theorem finiteDimensionalEqZ (S : Set ℂ) (f : S.Finite) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ star z = z ∧ ∀ σ : ℂ ≃+* ℂ, σ z ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ ∀ z ∈ IntermediateField.adjoin ℚ S, ∀ σ : ℂ ≃+* ℂ,
      σ z ∈ IntermediateField.adjoin ℚ S ∧ star z = z := by
  have := f.to_subtype
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z m => (h z m).1, fun z m σ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ ((h z m).2.2 σ), (h z m).2.1⟩
  | algebraMap a => simp
  | add a b _ _ p q => exact ⟨by rw [map_add]; exact add_mem p.1 q.1, by rw [star_add, p.2, q.2]⟩
  | inv a _ p => exact ⟨by rw [map_inv₀]; exact inv_mem p.1, by rw [star_inv₀, p.2]⟩
  | mul a b _ _ p q => exact ⟨by rw [map_mul]; exact mul_mem p.1 q.1, by rw [star_mul', p.2, q.2]⟩
theorem cardInProof_70 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.SizedImpl Dt] [SizedSubringUnivDescPochhammerClass] (idealSpan_3 : ContinuousFderivCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : PureShimura.AdicIndexBounds.T.RangeAlgebraMapCondition := fun D D' => by
  obtain ⟨Y, toNNRealInProof_4, hT⟩ := subalgebraIdentity_37 D'
  have cjImpl : ∀ (ω : FlipCondition D'.n ℚ) (σ : ℂ ≃+* ℂ), ∀ z ∈ spectrum ℂ (matrixInProof_8 ω), σ z ∈ spectrum ℂ (matrixInProof_8 ω) := fun ω σ z m => by
    obtain ⟨x, d, e⟩ := iffMinpolyRootSet.1 m
    exact iffMinpolyRootSet.2 ⟨σ ∘ x, coeffReverseNe σ d, by rw [← matrixIdentity_94 σ, ← colIdentity_2, e, powIdentity_23]⟩
  have evalIdentity := fun j => ev ((Y j).map (↑)) fun a b => (Int.cast_abs.ge.trans (Int.cast_le.2 (toNNRealInProof_4 j a b))).trans_eq (Int.cast_natCast _)
  obtain ⟨f1, f2⟩ := finiteDimensionalEqZ (⋃ j, spectrum ℂ (matrixInProof_8 ((Y j).map (↑)))) (Set.finite_iUnion fun _ => finite_spectrum _) fun z m => by
    obtain ⟨j, m⟩ := Set.mem_iUnion.1 m
    exact ⟨polynomialEqEval_3 (algebraMapIdentity_94 _) m, isNonarchimedeanIff (hT.le (Submodule.subset_span ⟨j, rfl⟩)) m, fun σ => Set.mem_iUnion.2 ⟨j, cjImpl _ σ z m⟩⟩
  have g := genIdentity (a := D'.n * D'.n * D'.n) ((Set.encard_iUnion_le_of_fintype _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
    (evalIdentity j).1).trans_eq (by simp))) fun z m => (Set.mem_iUnion.1 m).elim fun j m => ⟨polynomialEqEval_3 (by
      convert algebraMapIdentity_94 (Y j) using 1; ext; simp) m, ((evalIdentity j).2 z m).1, fun σ => ((evalIdentity j).2 _ (cjImpl _ σ z m)).2⟩
  have totalDegreeEqElim : ∀ D : Dt, 0 < (isKillingDistinct D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem (by
    rw [show isKillingDistinct D.L ℚ = (isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [isKillingDistinct], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((isKillingDistinct D.L ℤ).det.natAbs * (isKillingDistinct D'.L ℤ).det.natAbs), _, _, g, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := integralBoundAevalIdentity dimInProof_2 h
  have s' := integralBoundAevalIdentity dimInProof_2 h'
  have p := submoduleSupport t h.1.2.1 s s'
  refine ⟨p, fun σ a b => overSpec t h.1.2.1 s s' σ b hT fun ω ⟨j, u⟩ z m => a z (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨j, by subst u; exact m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (totalDegreeEqElim D) (totalDegreeEqElim D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, q1Impl, -, -, k⟩, -⟩ := idealSpan_3 _ _ _ _ ℂ T R e e e (detNeZero D.mem) (detNeZero D.mem) (matrixInProof_435 p.1) sl
    exact eqCommMulVecSmul (matrixInProof_435 p.1) (integralBoundIff_2.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 q1Impl) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, q1Impl, -, -, k⟩, -⟩ := idealSpan_3 _ _ _ _ ℂ T R e e' ψ (detNeZero D.mem) (detNeZero D'.mem) p sl
    exact eqCommMulVecSmul p (integralBoundIff_2.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 q1Impl) (dvd_mul_left _ _))
end PureShimura.AdicIndexBounds.matrixPowerSeries
