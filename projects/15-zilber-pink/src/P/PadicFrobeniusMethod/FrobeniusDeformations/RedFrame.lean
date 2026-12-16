import P.PadicFrobeniusMethod.FrobeniusDeformations.SubalgebraSubtypeCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
import P.PadicFrobeniusMethod.FrobeniusDeformations.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' M d : ℕ} {a : EtaleCoordinates e.w 𝒞 e.s L}
  {a' : EtaleCoordinates e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : FlipCondition D.n ℚ} {P P' Q : Pt e} {b h h' : FlipCondition e.s.N e.K}
  {G G₀ k : FlipCondition e.s.N e.W} {x : a.R →+* e.W}
theorem mvPolynomialTop_10 (w : SubringCountableCondition) (n : SubalgebraMvPolynomialCondition) : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) IsLocalRingSubalgebraCondition := PureShimura.PadicFrobenius.X.ExponentiationCondition.up ( (mvPolynomialInProof_252 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (subringInProof_56 w l j fun _ => trivial))
def redFrame {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {X : Prop} {S : MulIdentityMvPolynomialCondition} (_ : X = ExponentiationCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) S) (e : padicAlgCl D 𝒞 p) : Prop := S e
namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e)
include κ
variable (red : redFrame (rfl : MvPolynomialTopCondition_5 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (natIdealIdentity : redFrame (rfl : MvPolynomialTopCondition_11 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e)
include natIdealIdentity
theorem bMemSubalgebra_3 (f : frameInProof P h b) : b ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (natIdealIdentity.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (dualNumberModel u) (ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem _ trivial trivial)))) (κ.dotProductInProof (subalgebraMembership_2 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.dotProductInProof (subalgebraMembership_2 m.1)).1, mul_one, ← mul_assoc, (κ.dotProductInProof m.1).1, one_mul] at this
include red
theorem frameInProof_76 (f : frameInProof P h b) {θ} (m : θ ∈ e.subfieldOneMem) : frameInProof (P.existsDetNatAbs θ) h b := by
  obtain ⟨k, mk, fkImpl, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (natIdealIdentity.2 P _ b w).2.2.1 θ m
  obtain ⟨heightLeExp, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.dotProductInProof heightLeExp).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (polynomialNatAbs _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', mulEqSubmodule fkImpl fun i j l => Subtype.ext
    (aIdentityAddMem f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ submoduleInProof_18.oneApplyNeAckMembership) i j l), mul_assoc h k k' ▸ w'⟩
omit natIdealIdentity
theorem existsSubringFrame (leRflUnit : IsLocalRingSubalgebraCondition e) (m : intermediateFieldMatrix P h b) (s : e.SubalgebraToSubringCondition h h') (w : e.Wf ⊤ b h' G) : ∃ Q, subringInProof_13 P Q ∧ frameInProof Q h' b := by
  obtain ⟨heightLeExp, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, ackBound_6⟩ := κ.subalgebraEqTop mk
  have cm := continuousAtGtOfReal (κ.isUnitOfMulEqOne heightLeExp z w.2.2) (analyticAtGtDet ackBound_6)
  obtain ⟨g, elimMono, rfl⟩ := w.2.1
  obtain ⟨g₁, hSubmoduleLift, s⟩ := κ.submoduleInProof_116 t.1 κ.pW κ.liftInProof ⟨φ, l, fb⟩
  have idealIdentity := κ.k.idealIdentity _ _ _ (submoduleInProof_18.phiReplace e t.1 l) _ _ _ x (κ.pderivEqTotalDegree κ.pW)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := idealIdentity.2 _ (isAlgebraicValuation ackBound_6) fun i j q => FrobeniusMatrices.polynomialIdentity κ.liftInProof (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximalIdealEqIdeal ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.toRingHomSubtype * derivationSubmodule p e.H e.μ e.W = derivationSubmodule p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet hSubmoduleLift)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 j); omega⟩
      rw [derivationSubmodule, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.pW.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := idealIdentity.1 Z lo
  obtain ⟨rangeInclusionDep, ratFunc_6⟩ := κ.subalgebraIdeal t.1 (κ.pderivEqTotalDegree κ.pW) m (submoduleNilCons ty)
  have ae := (κ.valuationLtOne κ.pW).submoduleIsUnitIffIsUnitDet (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := mulEqSubmodule f (insertDistinct f' (analyticAtGtDet (addMemIsUnitNonsingInvIff rangeInclusionDep ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet ae)] at f
  have divisorsImageInr : Y⁻¹.map e.W.subtype ∈ _ := evalIff_3 (analyticAtGtDet rangeInclusionDep) e.W.subtype ▸ (κ.subalgebraEqTop (supLeMaxBoundMem e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.valuationLtOne κ.pW).powEqDet)) (fun w _ => w.2) (leRflUnit _ (.id _) Y rangeInclusionDep (κ.maximalIdealEqIdeal ▸ ratFunc_6)))).1
  obtain ⟨Q, fractionRingAlgebraMap, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (valuationBound _ _).1 (ringHomMapDetGt m _ κ.aevalIdentity_5.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', modelInProof_50⟩ := κ.existsSubmodulePhiReplace t.1 κ.pW κ.liftInProof x'
  refine ⟨Q, ⟨fractionRingAlgebraMap, c, _, _, _, φ, p, _, ?_, t', ?_, idealSpan_5 ty e.ι (idealBound_15 _)⟩, _, mul_mem mk' divisorsImageInr, ?_, ?_⟩
  · rwa [← mvPolynomialBound, ← polynomialNatAbs, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (analyticAtGtDet rangeInclusionDep), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.submoduleSubgroup
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast mvPolynomialIsHomogeneous.one_lt)) (by omega)
  · rw [← evalIff_3 (analyticAtGtDet ackBound_6), ← Matrix.map_mul]; exact kerRange f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.dotProductInProof (dualNumberModel mk)).1, one_mul]
    exact ⟨mul_mem heightLeExp (dualNumberModel divisorsImageInr), c, x', t', φ', G', l', modelInProof_50, subtypeIdentity_4 z
      (continuousAtGtOfReal (κ.submodulePhiReplace_2 t.1 κ.pW κ.liftInProof ⟨φ, l, fb⟩ ⟨φ', l', modelInProof_50⟩ (submoduleNilCons ty)) (analyticAtGtDet rangeInclusionDep))⟩
end submoduleSubmonoidEnd
theorem mvPolynomialTop_18 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (leRflUnit : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) IsLocalRingSubalgebraCondition) (red : MvPolynomialTopCondition_5) (natIdealIdentity : MvPolynomialTopCondition_11) : MvPolynomialTopCondition_48 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( (k.depGt (leRflUnit.depGt (ExponentiationCondition.depGt red natIdealIdentity))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.existsMkAckBound f, fun _ t => depIdentity_6 t f, fun _ => κ.frameInProof_76 r s f,
    fun N _ _ w => succMulMemMap (κ.bMemSubalgebra_3 s f) w N⟩, fun _ _ => κ.existsSubringFrame r n⟩)
end PureShimura.PadicFrobenius.X
