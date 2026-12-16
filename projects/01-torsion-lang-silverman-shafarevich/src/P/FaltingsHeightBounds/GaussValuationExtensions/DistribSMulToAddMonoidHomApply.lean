import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
import P.EffectiveAbelianVarieties.RationalPeriodLattices.ValuationIdentityNeForm
import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct

namespace Arithmetic.AbelianHeights.Dual.BijectiveConditionDenseRange

open ExplicitAbelianVarieties ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem intermediateFieldIdentity_30 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin g))
    (b : toLexInProof (Fin g) M) :
    expInProof_2 M Ω (ThetaCharacteristics.K.mapsToIdentity Ω a) b = ex (-(ofRealIdentity a.1 ⬝ᵥ ThetaCharacteristics.K.mapsToIdentity Ω a)) * phaseInProof_2 b * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) a := by
  have e := congrFun (inrIdentity_4 (P := (Ω, ThetaCharacteristics.K.mapsToIdentity Ω a)) h b) (.inl (.inl true))
  simp only [inlIsRight, elimInProof_22, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, inlInrTerm,
    inlInr_13, one_mul] at e
  rw [e, intermediateFieldEqTerm h.1, mul_mul_mul_comm, ← addEqMul_2, neg_add_cancel, oneIdentity_14, one_mul]

theorem mulIdentity_1263 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (w : Fin g → ℂ) (b : toLexInProof (Fin g) M) :
    expInProof_2 M Ω ((M : ℂ) • w) b = phaseInProof_2 b * periodPair M Ω w b := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • ThetaCharacteristics.K.mapsToIdentity Ω a = ThetaCharacteristics.K.mapsToIdentity Ω ((M : ℝ) • a) := by
    rw [smulFstSmulSndEq, Complex.ofReal_natCast]
  have e₂ : algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) ((M : ℝ) • a) = inlIdentity M Ω a b := rfl
  rw [e₁, intermediateFieldIdentity_30 h, e₂, subringMvPolynomial.inlIdentityEqPow h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, symEq_2,
    smulFstSmulSndEq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (ofRealIdentity a.1 ⬝ᵥ ThetaCharacteristics.K.mapsToIdentity Ω a)))) * ex ((M : ℂ) ^ 2 * (ofRealIdentity a.1 ⬝ᵥ ThetaCharacteristics.K.mapsToIdentity Ω a)) = 1 := by
    rw [← addEqMul_2, show -((M : ℂ) * ((M : ℂ) * (ofRealIdentity a.1 ⬝ᵥ ThetaCharacteristics.K.mapsToIdentity Ω a))) + (M : ℂ) ^ 2 * (ofRealIdentity a.1 ⬝ᵥ ThetaCharacteristics.K.mapsToIdentity Ω a) = 0 by ring,
      oneIdentity_14]
  linear_combination (phaseInProof_2 b * periodPair M Ω (ThetaCharacteristics.K.mapsToIdentity Ω a) b) * e₃

private theorem differentiableMapNeZeroIff (h : AddSubgroupDifferentiableData f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : AddSubgroupDifferentiableData (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.matrixIsSymm z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem iffDistribSMulToAddMonoidHom {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem distribSMulToAddMonoidHom_3 (h : AddSubgroupDifferentiableData f Λ) {c : ℂ} (hc : c ≠ 0) :
    AddSubgroupDifferentiableData (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.matrixIsSymm _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, iffDistribSMulToAddMonoidHom hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (iffDistribSMulToAddMonoidHom hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def addSubgroupInProof_20 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (addSubgroupInProof_3 τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem addSubgroupIff_10 {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ addSubgroupInProof_20 τ M ↔ BijectiveCondition τ M z := by
  simp only [addSubgroupInProof_20, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, addSubgroupInProof_3,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, BijectiveCondition, Dual.mapsToIdentity]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : SiegelAlgebraMapCondition τ) :
    ChartsAndUniformization.DimFinrankCondition (algebraMap AlgebraicClosureCarrier ℂ) (addSubgroupInProof_20 τ M) (expInProof_2 M τ) := by
  have s : subringMvPolynomial τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (toLexInProof (Fin g) M → ℂ) ≃L[ℂ] (toLexInProof (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (phaseInProof_2 b) (valueNeZero_7 _))
  have hf : (fun z => (L ∘ periodPair M τ) ((M : ℂ)⁻¹ • z)) = expInProof_2 M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [mulIdentity_1263 s]
    exact mul_comm _ _
  have E : AddSubgroupDifferentiableData (expInProof_2 M τ) (addSubgroupInProof_20 τ M) := by
    rw [← hf]
    exact distribSMulToAddMonoidHom_3 (differentiableMapNeZeroIff (addSubgroupInProof_9 s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.matrixIsSymm, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (addSubgroupIff_10 _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.mapsToIdentity τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.mapsToIdentity, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end Arithmetic.AbelianHeights.Dual.BijectiveConditionDenseRange
