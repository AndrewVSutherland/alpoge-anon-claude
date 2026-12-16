module
public import P.SmallPlaneModels.FunctionFieldReduction.TranscendentalPowMemMem
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne
public import P.SmallPlaneModels.FunctionFieldReduction.TranscendentalTranscendental
public import P.SmallPlaneModels.FunctionFieldReduction.ExistsExpChar

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

omit [IsAlgClosed k] [IsAlgClosed cardFactorial] in
private theorem MemTranscendentalTranscendentalData.oneStrictBound_127 {t : L} (ht : R.MemTranscendentalTranscendentalData t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f : L} (hvImpl : R.valuationValueGroup f < 1) : R.valuationValueGroup (d f) < 1 := by
  rcases eq_or_ne f 0 with rfl | rEqZero
  · simp
  obtain ⟨c, hc⟩ := ht.algebraMapEqOne_3 rEqZero
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcf : c • f ∈ R.W := iffValuationLeOneIff.2 hc.le
  have e : f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hvc : R.valuationValueGroup (algebraMap k L c⁻¹) = R.valuationValueGroup f := by
    have h := congrArg R.valuationValueGroup e
    rw [Algebra.smul_def c⁻¹, map_mul, hc, mul_one] at h
    exact h.symm
  have hdfImpl : d f = c⁻¹ • d (c • f) := by rw [← d.map_smul, ← e]
  rw [hdfImpl, Algebra.smul_def, map_mul, hvc]
  calc R.valuationValueGroup f * R.valuationValueGroup (d (c • f)) ≤ R.valuationValueGroup f * 1 :=
        mul_le_mul_of_nonneg_left (iffValuationLeOneIff.1 (hd _ hcf)) zero_le
    _ < 1 := by rwa [mul_one]

omit [IsAlgClosed k] [IsAlgClosed cardFactorial] in
private theorem MemTranscendentalTranscendentalData.residueIffSubMemEq {t : L} (ht : R.MemTranscendentalTranscendentalData t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) (hfg : R.existsPresheafStalk f = R.existsPresheafStalk g) :
    R.existsPresheafStalk (d f) = R.existsPresheafStalk (d g) := by
  have hvImpl : R.valuationValueGroup (f - g) < 1 :=
    (residueIff (sub_mem hf hg)).1 (by rw [subIdentity_44 hf hg, hfg, sub_self])
  have h := ht.oneStrictBound_127 d hd hvImpl
  rw [map_sub] at h
  have h0 := (residueIff (sub_mem (hd f hf) (hd g hg))).2 h
  rwa [subIdentity_44 (hd f hf) (hd g hg), sub_eq_zero] at h0

omit [IsAlgClosed k] [IsAlgClosed cardFactorial] in
theorem MemTranscendentalTranscendentalData.existsDerivationCardFactorial {t : L} (ht : R.MemTranscendentalTranscendentalData t) (d : Derivation k L L)
    (hd : ∀ f ∈ R.W, d f ∈ R.W) :
    ∃ dbImpl : Derivation cardFactorial FrameCondition FrameCondition, ∀ f ∈ R.W, R.existsPresheafStalk (d f) = dbImpl (R.existsPresheafStalk f) := by
  choose lift liftHlift_4 hlift using R.bIdentity_7
  have hφ : ∀ f ∈ R.W, R.existsPresheafStalk (d (lift (R.existsPresheafStalk f))) = R.existsPresheafStalk (d f) :=
    fun f hf => ht.residueIffSubMemEq d hd (liftHlift_4 _) hf (hlift _)
  let φ : FrameCondition →ₗ[cardFactorial] FrameCondition :=
    { toFun := fun b => R.existsPresheafStalk (d (lift b))
      map_add' := fun b c => by
        have e : b + c = R.existsPresheafStalk (lift b + lift c) := by
          rw [huHcardIdentity (liftHlift_4 b) (liftHlift_4 c), hlift, hlift]
        rw [e, hφ _ (add_mem (liftHlift_4 b) (liftHlift_4 c)), map_add,
          huHcardIdentity (hd _ (liftHlift_4 b)) (hd _ (liftHlift_4 c))]
      map_smul' := fun a b => by
        obtain ⟨α, hα, rfl⟩ := R.bIdentity_12 a
        have hs := algebraMapEqMul hα (liftHlift_4 b)
        have e : R.cardFactorial_5 α • b = R.existsPresheafStalk (α • lift b) := by rw [hs.2, hlift]
        rw [RingHom.id_apply, e, hφ _ hs.1, d.map_smul, (algebraMapEqMul hα (hd _ (liftHlift_4 b))).2] }
  refine ⟨Derivation.mk' φ fun b c => ?_, fun f hf => ?_⟩
  · have e : b * c = R.existsPresheafStalk (lift b * lift c) := by
      rw [huHcardIdentity_2 (liftHlift_4 b) (liftHlift_4 c), hlift, hlift]
    have hb := hd _ (liftHlift_4 b)
    have hc := hd _ (liftHlift_4 c)
    show R.existsPresheafStalk (d (lift (b * c))) = b • R.existsPresheafStalk (d (lift c)) + c • R.existsPresheafStalk (d (lift b))
    rw [e, hφ _ (mul_mem (liftHlift_4 b) (liftHlift_4 c)), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      huHcardIdentity (mul_mem (liftHlift_4 b) hc) (mul_mem (liftHlift_4 c) hb), huHcardIdentity_2 (liftHlift_4 b) hc,
      huHcardIdentity_2 (liftHlift_4 c) hb, hlift, hlift, smul_eq_mul, smul_eq_mul]
  · exact (hφ f hf).symm

theorem MemTranscendentalTranscendentalData.hsOneMem {x : L} (hx : R.MemTranscendentalTranscendentalData x) (hs : CoeffSubfieldCondition k x)
    (hs' : CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk x)) : R.DependentCondition x := by
  obtain ⟨y, hy, hfr⟩ := hx.finrankGtPow_2 hs'
  have hmem : ∀ f ∈ R.W, derivationRatFunc k x f ∈ R.W := fun f hf =>
    hfr.transcendentalPowMemMem hy hs' (derivationRatFunc k x) (by rw [oneIdentity_3 hs]; exact one_mem _) hf
  obtain ⟨dbImpl, hdb⟩ := hx.existsDerivationCardFactorial (derivationRatFunc k x) hmem
  have h1 : dbImpl (R.existsPresheafStalk x) = 1 := by rw [← hdb x hx.mem, oneIdentity_3 hs, huHcardEqOne]
  refine ⟨hx.mem, hs, hs', hmem, fun f hf => ?_⟩
  rw [hdb f hf, dIdentity hs' dbImpl, Derivation.smul_apply, h1, one_smul]

private theorem degreeBoundInProof_9 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) : D.degree ≤ E.degree := by
  have h0 : 0 ≤ (E - D).degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_nonneg fun P _ => sub_nonneg.2 (h P)
  rw [map_sub] at h0
  linarith

theorem IsSmoothIsSaturatedCondition.existsCardFactorial_3 (h : R.IsSmoothIsSaturatedCondition) :
    ∃ x, R.MemTranscendentalTranscendentalData x ∧ CoeffSubfieldCondition cardFactorial (R.existsPresheafStalk x) := by
  classical
  obtain ⟨t, ht⟩ := h.algebraMapInProof_15
  obtain ⟨Q, hQ⟩ := existsHeightOneSpectrumAsIdeal ht.transcendental (0 : cardFactorial)
  have elimInProof_170 : Q.1 (R.existsPresheafStalk t) ≤ 1 := by simpa using hQ.le
  obtain ⟨m₀, hm₀⟩ := valuationIdentityIdentity_16 ht.transcendental elimInProof_170
  obtain ⟨m₁, hm₁⟩ := ht.cardFactorialEqB h.genusIdentity
  set m := max m₀ m₁
  obtain ⟨b, hbL, hb0Impl, hBMemRoots, hbSImpl⟩ := hm₀ m (le_max_left _ _) (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻.support
  obtain ⟨a, hALeL, haW, hab⟩ := hm₁ m (le_max_right _ _) b hbL
  have hTranscendentalEqBy_2 : Transcendental cardFactorial b := by
    rw [transcendentalIffRange]
    rintro ⟨c, rfl⟩
    rw [valuationSubringInProof.algebraMapEqZero] at hBMemRoots
    exact zero_ne_one hBMemRoots
  have hle : m • (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻ ≤ (natDegreeBound cardFactorial b)⁻ := by
    intro P
    by_cases hP : P ∈ (natDegreeBound cardFactorial (R.existsPresheafStalk t))⁻.support
    · have hPQ : P ≠ Q := by
        rintro rfl
        exact (Finsupp.mem_support_iff.1 hP) ((iffMaxIdentityMaxEqRightIff).2 elimInProof_170)
      have hordImpl := hbSImpl P hP hPQ
      rw [← valuationIdentityIdentity_3] at hordImpl
      rw [negPart_def (natDegreeBound cardFactorial b), Finsupp.sup_apply, Finsupp.neg_apply, hordImpl, neg_neg]
      exact le_sup_left
    · rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 hP, smul_zero]
      exact (negPart_nonneg (natDegreeBound cardFactorial b)) P
  refine ⟨a, transcendentalTranscendental_2 (hab ▸ hTranscendentalEqBy_2) (nsmul_nonneg (negPart_nonneg _) m) hALeL ?_, ?_⟩
  · rw [hab, map_nsmul, ← ht.cardFactorialEqDegree, ← map_nsmul]
    exact degreeBoundInProof_9 hle
  · rw [hab]
    exact ⟨hTranscendentalEqBy_2, isSeparableInProof Q hBMemRoots⟩

theorem IsSmoothIsSaturatedCondition.existsAlgebraMap [CharZero k] (h : R.IsSmoothIsSaturatedCondition) : ∃ x, R.DependentCondition x := by
  obtain ⟨x, hx, hs'⟩ := h.existsCardFactorial_3
  have htrImpl := transcendentalInProof hx.transcendental
  have := finiteDimensionalInProof htrImpl
  exact ⟨x, hx.hsOneMem ⟨htrImpl, inferInstance⟩ hs'⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
