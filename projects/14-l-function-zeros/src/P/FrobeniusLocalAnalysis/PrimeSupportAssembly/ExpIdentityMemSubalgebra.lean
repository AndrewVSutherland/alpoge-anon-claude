module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant2
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AevalIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FieldIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.InfinitePlaceLocalResolutionData2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.expIdentityMemSubalgebra_2 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∃ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) ∧
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      ∀ p ∈ R.logLeFinrank,
        ∑ b, (((R.L' p).A : ℝ) * rangeIoi_6 subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) + (R.L' p).CardZModCondition (R.localResolutionData_3 p.1 p.2 b)) -
            (subalgebraInProof.I + 1) * subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ) ≤
          (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', countablePolynomial, hP⟩ := LocalResolutionData.infinitePlaceLocalResolutionData hH 3 2
  obtain ⟨c₁, h₁⟩ := MemSuppDivLeSelfTheory.gamPrimitiveElementConstant hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := MemSuppDivLeSelfTheory.aevalIdentity_4 hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := MemSuppDivLeSelfTheory.fieldIdentity (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ countablePolynomial), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, hx₃⟩ := h₃ gamPrimitiveElementConstant_8 (le_trans (by omega) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun subalgebraInProof R hx => ?_⟩
  have hx1 : x₁ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hPowLeX_3 : (1 : ℝ) ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ subalgebraInProof R hx2
  have hT' : ∀ (p : R.supp) (b : Fin subalgebraInProof.I), _ := fun p b => (hT p).2 b
  choose v hvImpl using hT'
  refine ⟨v, fun p b => (hvImpl p b).1, fun X Xb hJU p hp => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  obtain ⟨hLinearIndependentGt, hS, hS', hr, hsA, hβ, finsuppSingle_53, hbEq⟩ := hx₃ subalgebraInProof R hx3 p
  have hB := hx₁ subalgebraInProof R hx1 p hp (v p) (fun b => (hvImpl p b).1) X Xb hJU
  have epInProof_3 : (R.L' p).SubringLamCondition countablePolynomial := LocalResolutionData.SubringLamCondition.mono (le_trans (by omega) hc) (R.hZBound_2 p.1 p.2)
  have hPc : ∀ k : R.cardCharZero,
      (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p (R.subalgebraInProof_18 k))) subalgebraInProof.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.valuationSubringSubalgebra p.1).b (R.ℛ.fractionRingAlgebraMap ((R.L' p).idealInclusion ((R.L' p).flat subalgebraInProof.a₀ (R.S k))) subalgebraInProof.q (X k))
          ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.submoduleEqv p.1 p.2 (v p) X Xb)) := fun k =>
    hP (R.L' p) epInProof_3 R.subalgebraInProof_18 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q R.q' X Xb (hLinearIndependentGt X Xb hJU) (subalgebraInProof.mvPolynomialInProof_5 / 2)
      (fun b => (R.L' p).coneAckMembershipNe (v p b)) (subalgebraInProof.bMembership p.1) (fun b => (hvImpl p b).1.2.2.2.1) (fun b => (hvImpl p b).2.1)
      hS hS' hr (fun b => (hvImpl p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have hbasisInl : ∀ b, _ := fun b => (hvImpl p b).2.2.2 X Xb hJU
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hbasisInl b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have e3Impl : ∀ T : Fin subalgebraInProof.I → R.cardCharZero → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b), T b k) = ∑ k, T (R.subalgebraInProof_18 k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.subalgebraInProof_18 (fun k => T (R.subalgebraInProof_18 k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (e3Impl _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have hSubalgebraEqPowNonneg : 0 ≤ subalgebraInProof.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ subalgebraInProof.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ subalgebraInProof.I * (subalgebraInProof.bMembership p.1 * subalgebraInProof.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg hbEq hSubalgebraEqPowNonneg)
  nlinarith [hB, e1, e2, finsuppSingle_53, hP0, mul_nonneg hbEq hSubalgebraEqPowNonneg]

end ArtinLSeries
