import P.PadicFrobeniusMethod.EffectiveSizeLevels.SMemEval
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ToSubringCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PadicFrobenius (matrixInProof_24)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ : LtImpl l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ realInProof_38 t : FlipCondition n F}
variable (E : matrixInProof_24 p ε K F)
theorem mulMemTop_2 : PadicFrobenius.SubalgebraCondition_8 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.matrixSubring_3
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.isDiscreteValuationRingNeTop.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => isRelPrimeBind E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : TopSubringTopEquivLeftInvEqRightData H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have hBsInProof := (dotProductInProof E γ).d.toTwoFamGenSymData
  have finiteIndexInProof_23 := (equivFinInProof E γ).d.toTwoFamGenSymData
  have hMapMatrix := toSubringInProof_2 E γ
  obtain ⟨r1, r2, addBound⟩ := mulIdentity_117 finiteIndexInProof_23 h
  obtain ⟨w, m, hw, m1, prodEqMul, maxLeMaxRightMap, ⟨s, s1, w', s2, s3Impl⟩, g, g0Impl, ν, hν, ⟨k, k1Impl, r⟩, y, y1Impl, y2, hRLeY⟩ := cardBound_65 E γ
    (canonicalHeights_11 E γ (u c2 (by omega)) (isRelPrimeBind E (Nat.coprime_of_lt_prime E.isDiscreteValuationRingNeTop.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (submoduleMatrixTwo E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := mulIdentity_117 hBsInProof g0Impl
  obtain ⟨k2Impl, k3, k4⟩ := mulIdentity_117 finiteIndexInProof_23 k1Impl
  have valuationSubringInProof_117 := mulEqOne_6 (powIdentity_13 (H := H) ν E.v) k3
  have r' : ϱ⁻¹ = k⁻¹ * H.finrankEqSubmodule (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ mulEqOne_6 (oneIdentity_15 E.ι g2) valuationSubringInProof_117)
  obtain ⟨t, t1, t2, k₀, t3Impl, univPiFinset, z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := subgroupEquivEval E valuationSubringInProof_117 (w := w) (by
    rwa [r', r, Matrix.map_mul, MvPolynomialTotalDegreeCondition, mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof)] at hw) γ hν k1Impl rfl m1 prodEqMul maxLeMaxRightMap (fun i f => f.2) (by omega)
  replace t3Impl := biSupMonoComapLe inf_le_left t3Impl
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := mulIdentity_117 hBsInProof (mul_mem t3Impl s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := supLeMaxBoundMem (E.σ : K →+* K) hBsInProof.two (toSubringMembership E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), submonoidEnd_2 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem q1Impl (xGtFromCols E γ hν (mul_mem (mul_mem g1 a) g0Impl) (by
      have := b.cjImpl (mMemSubring hMapMatrix k1Impl) (mMemSubring hMapMatrix k2Impl)
      rw [mul_one, k3, r', r] at this
      simpa only [tailIdentity, Matrix.map_mul, mul_assoc, overEqLift k3, k3, mul_one] using this))) (mul_mem t3Impl s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem g0Impl (diffHj le_top (mul_mem t3Impl s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ addBound).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ valuationSubringInProof_117).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← hRLeY, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 valuationSubringInProof_117, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨s4Impl, cardGt, synthInstanceCheckSynthOrder⟩ := mulIdentity_117 finiteIndexInProof_23 (toSubringMembership_2 E γ s1)
  have valuationSubringMembership : ProjectiveVarietiesCondition H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem q1Impl y1Impl) (sg (mul_mem (biSupMonoComapLe inf_le_left univPiFinset) s1)), ?_⟩, subringIff_6 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (submonoidEndIff.1 b), powMemToSubring E γ h h1 (a _ (.inl rfl)) bs ?_ y2 hRLeY pl rfl, s.map E.ι,
    ⟨diffHj le_top (toSubringMembership_2 E γ s1), fun j f => (valuationSubringMembership.ex finiteIndexInProof_23 (toSubringMembership_2 E γ s1) j).imp fun i e => valuationSubringMembership.scalarColumnImage f e.1⟩, _,
    mul_mem (mul_mem (toSubringMembership_2 E γ q1Impl) (biSupMonoComapLe inf_le_left z1Impl)) (toSubringMembership_2 E γ s1), submonoidEndIff.2 ?_, ?_⟩
  · rw [← subalgebraToRingHomEq E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.finrankEqSubmodule s3Impl, overEqLift (mulEqOne_24 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (mMemSubring hMapMatrix k2Impl) (subringIff_6.2 fun i j => ?_)) (mMemSubring hMapMatrix (toSubringMembership_2 E γ (mul_mem t3Impl s1)))
    rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.isDiscreteValuationRingNeTop.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((isUnitMemMaximalIdeal E.isDiscreteValuationRingNeTop.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem q1Impl y1Impl) (sg (mul_mem t3Impl s1))
  · have := z2Impl.cjImpl (mMemSubring hMapMatrix (toSubringMembership_2 E γ q1Impl)) (mMemSubring hMapMatrix (toSubringMembership_2 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, oneIdentity_15 E.ι q3Impl] at this
  · convert zMembership valuationSubringMembership cardGt powMemAddSubmonoid s3Impl using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at q2Impl
    simp only [mul_assoc, overEqLift (oneIdentity_15 E.ι continuousLinearMapInProof), overEqLift (oneIdentity_15 E.ι q2Impl)]
end PureShimura.ChevalleyGroups.TwoValMulTheory
