module

public import P.Framework.GaussianModelRealization.FlatEvaluations.MatrixGeneralLinearGroup
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AckMembershipIdentity

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SizedPrimeCondition

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem aevalIffIdentity_3 (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := if_pos le_rfl

theorem powIdentity_319 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : valuationBound_22 I x ^ 2 = PartitionPath.entropyProfilePairing I x x :=
  Real.sq_sqrt (valueNonneg_53 I x)

theorem aevalIffNegZero (h : TagMatrixCondition_4 F r) (hx : TagCondition I x)
    (one : ∀ y ≥ (0 : ℝ), r.ackMembership ⟨PartitionPath.zero, 0⟩ ⟨aevalIffEvalIff x y, 0⟩ = Real.exp (y ^ 2 * valuationBound_22 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.matrixInProof_112 (fun _ : Unit => ⟨PartitionPath.zero, 0⟩)
      (fun o : Bool => if o then ⟨aevalIffEvalIff x y, β⟩ else ⟨PartitionPath.zero, 0⟩) = expMax (y * valuationBound_22 I x) β 0) :
    FlatTendstoElimDistinctUltrafilter F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zero, 0⟩) (fun _ : Unit => ⟨aevalIffEvalIff x y, 0⟩) 1
      (fun _ => aevalIff_10 I) fun _ => hx.aevalIffEvalIff y).congr fun j => ?_
    simp only [neg_zero, onePointIdentity_2, adjoinIdentityIdentity]
    exact leAntisymmMatrixEq one_pos aevalIff_13 (eqvInProof_2 _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨PartitionPath.zero, 0⟩)
      (fun o : Bool => if o then ⟨aevalIffEvalIff x y, β⟩ else ⟨PartitionPath.zero, 0⟩) (fun _ _ => 1)
      (fun _ => aevalIff_10 I) fun o => by cases o; exacts [aevalIff_10 I, hx.aevalIffEvalIff y]).congr
      fun j => leAntisymmEq one_pos
        (fun _ => by simpa [onePointIdentity_2, mvPolynomialMatrix.MvPolynomialLenData] using aevalIff_13) (fun o => ?_) _
    cases o
    · simpa [onePointIdentity_2, mvPolynomialMatrix.MvPolynomialLenData] using aevalIff_13
    · exact eqvInProof_2 _

theorem chainGt (h0 : MatrixMoveTagData r) (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun _ : Bool => aevalIffEvalIff x) (fun _ : Bool => aevalIffEvalIff x) fun _ _ => PartitionPath.entropyProfilePairing I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix

theorem chainGtPowIdentity_2 (h : TagMatrixCondition_4 F r) (h0 : MatrixMoveTagData r) (hx : TagCondition I x) : FlatTendstoElimDistinctUltrafilter F I x :=
  have e := chainGt h0 hx
  have z : ∀ _ : Bool, aevalIffEvalIff x 0 = PartitionPath.zero := fun _ => aevalIffIdentity_3 x
  aevalIffNegZero h hx (fun y hy => by rw [e.ackMembershipEqExp z z true hy, powIdentity_319]; simp)
    fun y hy β => e.matrixEqMul_13 z z true hy β 0

theorem chainGtPowIdentity (hm : ExpMulCondition F F') (h : TagMatrixCondition_4 F r) (h0 : MatrixMoveTagData r) (hx : TagCondition I x) :
    FlatTendstoElimDistinctUltrafilter F' I x :=
  have e := chainGt h0 hx
  have z : ∀ _ : Bool, aevalIffEvalIff x 0 = PartitionPath.zero := fun _ => aevalIffIdentity_3 x
  aevalIffNegZero (h.matrixGeneralLinearGroup hm) hx
    (fun y hy => by rw [ackMembershipIdentity, e.ackMembershipEqExp_3 z z true hy, powIdentity_319]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.tagIdentity _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.existsCharZeroIsAlgClosed])
      (e.matrixEqMul_16 z z true hy β 0)

theorem subBound_20 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianRealReal_2 σ b ≤ 1 - gaussianRealReal_2 σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold gaussianRealReal_2
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end ArithmeticProofFramework.FlatRealization.SizedPrimeCondition
