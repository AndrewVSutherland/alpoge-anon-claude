import P.PadicFrobeniusMethod.TorusFrobeniusComparison.ToEToP
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MvPolynomialTopCondition2
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.CenterInvariant
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.EpsPadTheory
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
theorem incRowIdentity (elimBound : SubringCountableCondition) (mvPolynomialSubring : ProdSymCondition) (zMod_11 : NontrivialIsSaturatedCondition) (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) (subfieldNat : MvPolynomialTopCondition_12) (subringEqRingHom : MvPolynomialTopCondition_16) (nb : MvPolynomialTopCondition_19) (span : MvPolynomialTopCondition_55) (inc : MvPolynomialTopCondition_84)
    (leRflElimBound : MvPolynomialTopCondition_121) (rowIdentity_4 : MvPolynomialTopCondition_87) (autDepGt_2 : MvPolynomialTopCondition_157) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) : MvPolynomialTopCondition_65 := PureShimura.PadicFrobenius.SubgroupTopCondition.up (
  mvPolynomialDepGt (mvPolynomialToLoc (mvPolynomialInstMax inc)) <| mvPolynomialDepGt (mvPolynomialToLoc leRflElimBound) <| mvPolynomialDepGt rowIdentity_4 <| mvPolynomialDepGt autDepGt_2 <| mvPolynomialDepGt (matrixSubring ⟨elimBound, mvPolynomialSubring, zMod_11, el, eps, subfieldNat, subringEqRingHom, nb, span⟩) <|
    mvPolynomialTop fun D _ p _ e _ h3 _ κ _ autDepGt_2 _ rowIdentity_4 _ leRflElimBound _ inc k E₀ r M countableMvPolynomial a ha U φ I natDegreeEqQ n g m f v => by
  obtain ⟨c1, c2, -⟩ := rowIdentity_4 k E₀ r
  have hs : ∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, g ∈ HsImpl e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | mvPolynomialInProof
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (leRflElimBound k ⟨⟨HsImpl e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.toRingHomSubtype.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (autDepGt_2 k E₀ mvPolynomialInProof r)).ge m
  let J : CoprimeSupportSupMatrixToEData e k := ⟨M, countableMvPolynomial, a, ha, U, φ, I, natDegreeEqQ, n⟩
  refine κ.fixedFieldMemIcc r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.rtImpl r (submoduleSystem_6 al) on
  have P := κ.valuationInProof_2.2.1
  have i : SubalgebraSubringCondition e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : ChevalleyGroups.TwoFamGenSymData e.H ℂ := e.hH.1.valuationLtOne le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.mulIdentity_412 topEquivFin e (B.submoduleIff_12.1 (B.aMemSubmonoid_2 h3 matrixMvPolynomial arithmeticActionIdentity_3 (matrixMemSubgroupZMod h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← matrixIdentity_22]
        exact matrixInProof_124 e.addGtCard.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.addBound (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.withLpEqStar _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.mulEqOne m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.mulEqOne m₁
    have : padicIntDistinct e ε * g₁ = t * h₀ := gIdentity on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change padicIntDistinct e ε ∈ _
    rw [← mul_one (padicIntDistinct e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (ChevalleyGroups.gMembership ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.mulEqIsOfFinOrder J
  obtain ⟨y, ⟨y1Impl, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.natDegreeEqQ b i a2 derivationSubmodule_2 d1
  obtain ⟨x, ⟨x1, x2Impl⟩, -⟩ := t.un _ _ z G _ _ P κ.natDegreeEqQ b (aevalIdentityMembership I.fr.1 z) (kerRange I.fr.2.1 z) (aevalIdentitySumIdentityMap z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.valuationInProof_2.2.2.1.isPrime (y1Impl.trans x1.symm)
  rw [← t.hm.1.jjImpl, y1Impl, show z.comp J.U.j = _ from s] at c
  refine κ.centerInvariant (J := J) r m (hs _ (mulMemEvalCondition (evalConditionMembership κ.valuationLtOne m) m')) ⟨s, α, E, ε, submoduleSystem_6 al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (subalgebraEvalGt_2 κ.valuationLtOne m))]
  exact gInProof_2 (spanIffG x2Impl) (gInProof_2 c (spanIffMapMul_2 g' y2)))
end PureShimura.PadicEtaleCharts.EpsPadTheory
