module
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem DependentCondition.oneIdentity_96 {x z : L} (hx : R.DependentCondition x) (hz : z ∈ R.W)
    (hs : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk z)) : R.valuationValueGroup (derivationRatFunc k x z) = 1 := by
  refine isLocalRingIff.1 ?_
  rw [hx.hCardFactorialIdentity z hz]
  exact (iffMulIdentityOneIdentity hx.cardFactorial_10).1 hs

theorem DependentCondition.isSeparatingHquot {x z : L} (hx : R.DependentCondition x) (hz : z ∈ R.W)
    (hs : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk z)) : R.DependentCondition z := by
  have hw := hx.oneIdentity_96 hz hs
  have hw0 : derivationRatFunc k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : CoeffSubfieldCondition k z := (iffMulIdentityOneIdentity hx.isSeparating).2 hw0
  have hquot : ∀ f, derivationRatFunc k z f = derivationRatFunc k x f / derivationRatFunc k x z := fun f => by
    rw [mulIdentity_36 hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (mapInvInvOneMem (hx.hMem_11 f hf) hw).1
  · rw [hquot, (mapInvInvOneMem (hx.hMem_11 f hf) hw).2, hx.hCardFactorialIdentity f hf, hx.hCardFactorialIdentity z hz,
      mulIdentity_36 hx.cardFactorial_10 hs (R.existsPresheafStalk f),
      mul_div_cancel_left₀ _ ((iffMulIdentityOneIdentity hx.cardFactorial_10).1 hs)]

theorem IsSmoothIsSaturatedCondition.isAlgebraicZero_2 [CharZero k] (h : R.IsSmoothIsSaturatedCondition) {z : L}
    (hs : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk z)) : R.DependentCondition z := by
  obtain ⟨x, hx⟩ := h.existsAlgebraMap
  have hz : z ∈ R.W := by
    by_contra hz
    rw [valueEqZero_116 hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.isSeparatingHquot hz hs

theorem AlgebraMapGenusIdentityGenusSpanEq.existsAlgebraMap [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.AlgebraMapGenusIdentityGenusSpanEq K) :
    ∃ z : K, R.DependentCondition (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.algebraMapInProof_15
  have hg : R.IsSmoothIsSaturatedCondition := ⟨⟨_, hx0⟩, h.genusIdentity⟩
  obtain ⟨x, hx⟩ := hg.existsAlgebraMap
  obtain ⟨f, hf⟩ : ∃ f : K, derivationRatFunc cardFactorial (R.existsPresheafStalk x) (R.existsPresheafStalk (algebraMap K L f)) ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    have hkerImpl : ∀ b ∈ adjoin cardFactorial (Set.range fun f : K => R.existsPresheafStalk (algebraMap K L f)),
        derivationRatFunc cardFactorial (R.existsPresheafStalk x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact hallImpl f
      | algebraMap a => exact (derivationRatFunc cardFactorial (R.existsPresheafStalk x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := hkerImpl (R.existsPresheafStalk x) (by rw [h.intermediateFieldEqTop]; exact IntermediateField.mem_top)
    rw [oneIdentity_3 hx.cardFactorial_10] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.isAlgebraicZero_2 ((iffMulIdentityOneIdentity hx.cardFactorial_10).2 hf)⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
