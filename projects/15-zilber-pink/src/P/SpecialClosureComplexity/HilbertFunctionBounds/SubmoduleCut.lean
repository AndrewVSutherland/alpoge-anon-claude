import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModPolynomialIdentity
import P.SpecialClosureComplexity.HilbertFunctionBounds.GamMatrix2
import P.SpecialClosureComplexity.HilbertFunctionBounds.IsPullbackSpec

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Polynomial NumberField
open E (snocLast)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2)
open InvariantKernel (matrixInProof_8)
theorem submoduleCondition_32 (hO : SpecialClosureComplexity.ValuationSubringCondition_2) (hE : PtsMatrixCondition) (hA : SubsemiringDepAevalIffCondition) : PureShimuraBounds.NumberFieldFullCondition.SubmoduleCondition_36 := by
  rintro hC D R₀ submoduleInProof_30 sD factorialBoundIdentity _ hLe_70 ⟨gam_2, _, hT⟩ ⟨matrixInProof_11, _, hR⟩ hf
  have fx : ∀ (F : snocLast) [FiniteDimensional ℚ F] z, (∀ σ : valuationSubringArithmeticAction, ValuationAlgebraMapCondition F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => TendstoImplicitFunctionOfProdTheory.zMemF
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ PureShimuraBounds.A 4 R₀, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : SpecialClosureComplexity.SubmoduleSpanCondition_20 => h D.n) q := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, hC D.n⟩
  obtain ⟨⟨continuousGtFderiv, _, hD⟩, cBImpl, linearIndependentInProof_56, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  replace factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30 := le_trans factorialBoundIdentity hLe_70
  refine ⟨cBImpl, linearIndependentInProof_56, (((gam_2 + 2) * matrixInProof_11 + 2) * continuousGtFderiv + 2) * cBImpl + ((gam_2 + 2) * matrixInProof_11 + (((gam_2 + 2) * matrixInProof_11 + 2) * continuousGtFderiv + 2) * cBImpl) + 1, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y U B am totalDegreeIffEval valuationBound => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am totalDegreeIffEval valuationBound
  obtain ⟨R, q, hq, rtImpl, dg, submoduleInProof_2⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := powNeRootSet (minpoly.ne_zero_of_finite ℚ δ) q0 submoduleInProof_2
  obtain ⟨M, mulBoundInProof_3⟩ : ∃ M : snocLast, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, eSImpl, hS⟩, fd, rk, cm⟩ := detIdentity_2 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) rtImpl.pt.2.1 r2 mulBoundInProof_3
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have hMulBoundIdentity_2 : ζ ∈ M := mulBoundInProof_3 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have hMulBoundIdentity_14 (j) : IntegralBoundLieCondition M (R.π j) := fun a c => mulBoundInProof_3 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((rtImpl.pr j).2.2.1 a c)
  have naturalInProof_46 := hζ.ne_zero q0.ne'
  have hIsIntegralIdentity_35 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, hAddIdentity_93, mF⟩ : ∃ F : snocLast, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ mvPolynomialInProof_96, inf_le_left, fun _ => Iff.rfl⟩
  have subalgebraGt_2 {A : FlipCondition D.n ℂ} (p : IntegralBoundLieCondition M A) (r : A.map (starRingAut : valuationSubringArithmeticAction) = A) : IntegralBoundLieCondition F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion hAddIdentity_93).toLinearMap (IntermediateField.inclusion hAddIdentity_93).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : valuationSubringArithmeticAction) = R.π (R.valuationSubringInProof_2 j) := (rtImpl.pr j).2.2.2.2.1
  have IsCMConditionUniformBoundsCondition : integralBound 𝔱 ≤ integralBound U := Submodule.span_mono (Set.image_mono le)
  have constantCoeffEqAdd {a} (m : a ∈ integralBound U) := aevalIdentityAevalMem R (fun s p => lieSub_10 am.2.1 s (IsCMConditionUniformBoundsCondition p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => sD.1 (subMemSubmodule_2 Complex.ofRealHom (((PureShimura.L.xEqZero_2 D.mem
    (aEqB_2 fun a => ((R.mulEqDiagonal_2 _ (algLeCard R le_rfl e.elim)).1 _ (algLeCard R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (valueEqZero_36 _).symm))
  obtain ⟨ε, hε, e1, e2, e3Impl⟩ := mulIdentity_401 R D.mem i
  have hMapRingHomIdentity_2 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := aEqB_2 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have e4 (σ : valuationSubringArithmeticAction) (g : ValuationAlgebraMapCondition F σ (.refl ℂ)) : ε * ε.map σ = ε := (e3Impl _ (aevalGtEval σ hε) 1 (by
    have p : (R.π i + R.π (R.valuationSubringInProof_2 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.continuousLinearMapProj i).2.1, (R.continuousLinearMapProj i).2.2.1 _ fun e => by have := valuationSubringIdentity_15 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.valuationSubringInProof_2 i)).map σ = R.π i + R.π (R.valuationSubringInProof_2 i) := matrixReflEq (subalgebraGt_2 (A := R.π i + R.π (R.valuationSubringInProof_2 i)) (fun a c => add_mem (hMulBoundIdentity_14 _ a c) (hMulBoundIdentity_14 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, involutiveValuationSubring R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← ofRealIdentity_4, mul_add, hMapRingHomIdentity_2 e1, hMapRingHomIdentity_2 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (hAddIdentity_93 m) σ).1, by
      rw [← (cm z (hAddIdentity_93 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hAddIdentity_93).toLinearMap) (IntermediateField.inclusion hAddIdentity_93).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← e4 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, ofRealIdentity_4, existsPolyLie, mulIdentity_123 D (aevalGtEval σ hε) hε, e4 σ g,
        e4 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (e4 _ reflSymmApplyEq)
    (fun z => (R.continuousLinearMapProj i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (mulIdentity_511 R (fun s _ => c s) i).2.imp (e3Impl ω c)
  have valuationSubringValuation {A : FlipCondition D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ integralBound 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : MatrixCastCondition q A := fun a c => by
    rw [aEqSum_2 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (sumMembership_40 (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((hIsIntegralIdentity_35 _).sub isIntegral_one).mul ((rtImpl.pr j).2.1 a c)
  have : ∀ j, ∃ A : subalgebraInProof_2 D₁.n, (D₁.Hom D₁ A.1 ∧ MvPolynomialIsHomogeneousCondition_2 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ idealEqTop ℚ b.ι *ᵥ a = idealEqTop ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ idealEqTop ℚ b.ι *ᵥ a = idealEqTop ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ integralBound U) := fun j => by
    obtain ⟨ν, n1, n2Impl⟩ : ∃ ν, (R.z j ∉ integralBound U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ integralBound U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ integralBound U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (nBound_3 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (lieSub_10 am.2.1)
          (fun k m => (constantCoeffEqAdd (integralBoundBound starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← valuationStrictBound, (R.continuousLinearMapProj k).2.1, ← valueEqZero_36 (starRingAut : valuationSubringArithmeticAction)]; exact mt (subMemSubmodule_2 _) (R.continuousLinearMapProj k).1
    obtain ⟨t, g, t1, t2⟩ := powIdentity_190 R ν naturalInProof_46
    have nInProof_4 : ∀ s ∈ integralBound U, t.1 *ᵥ s = s := fun s m => algLeCard R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (constantCoeffEqAdd m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (n2Impl k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [aEqSum_2 R t1 t2]
      refine subalgebraGt_2 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem hMulBoundIdentity_2 _) (one_mem _)) (hMulBoundIdentity_14 k a c)
      · rw [Matrix.map_add _ (map_add _), matrixEqOne_4]
        refine congrArg _ ((map_sum (starRingAut : valuationSubringArithmeticAction).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (involutiveValuationSubring R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, valuationSubringIdentity_15, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ integralBound U, matrixInProof_8 A.1 *ᵥ matrixInProof_8 (idealEqTop ℚ b.ι) *ᵥ s = matrixInProof_8 (idealEqTop ℚ b.ι) *ᵥ s := fun s m => xEqY_39 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mulIdentity_23, ← ofRealIdentity_4, ← (iffSubmoduleMemIInf.1 g).2 _ hε, ← xIdentity_60 σ s, ← valuationStrictBound, ← valuationStrictBound,
        ← mulVec_mulVec, nInProof_4 _ (integralBoundBound σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ aevalIff_2 C w = matrixInProof_8 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (valuationStrictBound _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have mLeN := b.toAffinePoint.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, mLeN, ?_⟩)).2.2, mulEqA_2 b u rtImpl.pt.2.1 (valuationSubringValuation t1 t2)
      (valuationSubringValuation (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => aIdentity_7.1 (inv_mem (aIdentity_7.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => subMemSubmodule_2 (Rat.castHom ℂ) (by rw [valuationStrictBound, valuationStrictBound]; exact fU _ (castHomIff.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [subMemSubmodule_2 Complex.ofRealHom (x := aevalIff_2 A.1 (aevalIff_2 _ y)) (y := aevalIff_2 _ y) (by
        rw [rc, rc]
        exact fU _ (PureShimura.L.toCMemIntegralBound.2 fun φ => PureShimura.L.toRMemSubmodule.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ naturalInProof_46), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * matrixInProof_8 (idealEqTop ℚ b.ι) = ε := mulIdentity_23 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [valuationStrictBound] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (mulIdentity_511 R (fun s m => by rw [(iffSubmoduleMemIInf.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have toAffinePoint := b.toAffinePoint.2.2.1
  have h1 := finrankEqSubmodule le_rfl hq
  have ContainsSpecialLinearPtsCondition := b.toAffinePoint.2.1
  refine ⟨D₁, idealEqTop ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.toAffinePoint.1, n1, ⟨toAffinePoint.1.imp fun _ p => ⟨p.1, p.2.1.trans ContainsSpecialLinearPtsCondition, p.2.2⟩, toAffinePoint.2⟩,
    subInProof_43 h1 (finrankEqSubmodule (finrankEqSubmodule h1 (hD M F S q rk eSImpl hAddIdentity_93 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => castHomIff.1 ?_⟩,
    subMembershipMembership_2 b hE hA hε⟩
  have m := algLeCard R IsCMConditionUniformBoundsCondition fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := mulEqOne_8 toAffinePoint.2.1
  refine algLeCard R IsCMConditionUniformBoundsCondition fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← matrixEqOne_4 (Rat.castHom ℂ), ← hI, ofRealIdentity_4, ← mulVec_mulVec]
  refine (congrArg _ (xEqY_39 b fun σ => ?_)).trans (mulVec_zero _)
  have := (constantCoeffEqAdd (integralBoundBound σ m) j).resolve_right n
  rw [valuationStrictBound, mulVec_mulVec, ← (mulIdentity_511 R (fun s _ => aevalGtEval σ hε s) j).1, ← mulIdentity_23 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
namespace PureShimura.SpecialClosureComplexity.RankOneToCountableTheory
open Matrix PureShimura.Z.subringInProof BallDifferentiableOnCondition
open PureShimura.AdelicGaloisAction (subMembershipLePow arithmeticActionIdentity_2)
open PureShimura.AutomorphicForms.P (arithmeticActionIdentity arithmeticActionEqEval)
open PureShimura.H (valuationStrictBound)
open W (aevalIff_2)
open SiegelModularVarieties.F (isHomogeneousIdentity)
theorem submoduleCut (cn : AutomorphicForms.BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (k3 : SiegelModularVarieties.F.subgroupInProof_7) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (re : SubmoduleSubMembershipCondition) (elimInProof_5 : CutOutInWeightRowCondition) (S : EvenAevalIdentityValuationData) :
    PureShimuraBounds.NumberFieldFullCondition.subalgebraInProof_28 S := by
  rintro D n submoduleInProof_30 cr factorialBoundIdentity submoduleInProof_703 _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, polynomialMvPolynomial⟩
  have siImpl : W.IsStarProjectionCondition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.existsMvPolynomialIdeal.1
  obtain ⟨w₀, E₀, -⟩ := (polynomialMvPolynomial D 1 ((isKillingDistinct D.L ℤ).det.natAbs + 3) 3 siImpl (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (nIdentity_2 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have hDetEqBy_3 : ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ PureShimuraBounds.A 9 submoduleInProof_30 := by
    have := PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity submoduleInProof_703
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  generalize ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ hDetEqBy_3
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.existsFderivContDiff D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans hDetEqBy_3
    have := submoduleInProof_703.1
    have := (PureShimuraBounds.NumberFieldFullCondition.B.finrankDivLeSelfLe D).trans this
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y U B M₀ a d valuationBound m0 maxLeMaxRightMap => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, toAffinePoint, sz, inlInr_2, ht, hU, ex⟩ := ta y U B a d valuationBound
  obtain rfl : U = isPullbackSpec ι τ := Submodule.ext fun v => (hU v).trans mulActionIff.symm
  obtain ⟨w, E, -⟩ := (polynomialMvPolynomial D₁ ι (X + 3) 3 s₁ (by omega) ⟨toAffinePoint.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, toAffinePoint.2.1, toAffinePoint.2.2.1, toAffinePoint.2.2.2.1,
    toAffinePoint.2.2.2.2.1.trans (by push_cast; omega), toAffinePoint.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, j0Impl, re⟩ := re D D₁ ι X X siImpl s₁ toAffinePoint
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have M3Impl : 3 ∣ M := hM ▸ maxLeMaxRightMap.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨K, G⟩ := existsSubMembership b
  have A := al D M _ θ 𝒯 M0 M3Impl b
  have I := fun j => subsemiringDep_7 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.subMembership M, ∃ β ∈ D₁.subMembership 3, τ j * algebraMapIffMul γ = algebraMapIffMul β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := valuationIdentity_10 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (zModEqOne g)
    obtain ⟨β, b1Impl, b2Impl⟩ := ratLog (subsemiringDep_2 (subsemiringDep_2 (I j) (subsemiringDep_4 g)) (subsemiringDep_3 (I j))) s1 s2
    exact ⟨β, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 (I j))]⟩
  obtain ⟨T, u, v⟩ := existsSubMembership_3 I l cn c E M3Impl
  have im := toAffinePoint.2.2.2.1
  have up : ∀ β ∈ D.subMembership M, ∃ β₁ ∈ D₁.subMembership 3, (∀ x, aevalIff_2 ι (arithmeticAction β x) = arithmeticAction β₁ (aevalIff_2 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.subMembership 3, ∀ x,
      valuationStrictBound D₁ (τ j) (arithmeticAction β₁ x) = arithmeticAction ε (valuationStrictBound D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 M3Impl β g
    refine ⟨β₁, subMembershipLePow M3Impl p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 q).trans (L.mulIdentity_4 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13, ← mulIdentity_18, t.2, mulIdentity_18]
  have h := submoduleIffAevalIff_2.1 a.2.2
  have ws := (natDegreeEqQ toAffinePoint.2.2.1 I a.1 (im y a.1) h).2
  have idealEqTop : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (aevalIff_2 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ aevalIff_2 ι x ∈ ZsImpl τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (j0Impl x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨AutomorphicForms.P.mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
  rw [show fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact addSubgroupMembership g n.1)
    fun y n => xMembership ⟨n, L.yMemSubmodule⟩] at t1 t2
  replace t2 : SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) D.X = W.existsFderivContDiff D := by rw [t2, Dt.minpolyIdentity, inf_eq_right.2 fun _ _ => L.yMemSubmodule]; rfl
  obtain ⟨-, -, -, finsuppStrictBound, wd⟩ := E.pos
  refine fun k => sumDistinctLtSuccOfLe (elimInProof_5 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (subMembershipLePow M3Impl) _ (subMembershipLePow M3Impl) (ex M M0 M3Impl) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (baseSubMembershipSubset (subMembershipLePow ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.submoduleSpanInduction a)).2,
      ⟨(A _ _ (L.submoduleSpanInduction a)).1, ?_⟩, fun W ⟨toSubringMembership, le⟩ ge => ?_⟩, xMembership m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.spanBoundLeK y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, baseSubMembershipSubset (subMembershipLePow M3Impl) (E₀.isHomogeneousIdentity a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (idealEqTop _).2 ⟨addSubgroupMembership g n.1, im _ (addSubgroupMembership g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
  · haveI : Countable (FlipCondition D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (memPts D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := logLeFinrank k3 p2 b.model toSubringMembership ((Set.to_countable {γ : Fin s → memPts D₁.n | (∀ j, γ j ∈ D₁.subMembership 3) ∧
        ∃ y ∈ D.X, ∀ j, valuationStrictBound D₁ (algebraMapIffMul (γ j) * τ j) (aevalIff_2 ι y) = aevalIff_2 ι y}).image fun γ => fixedFieldMemIcc (D.subMembership M)
          {y ∈ D.X | ∀ j, valuationStrictBound D₁ (algebraMapIffMul (γ j) * τ j) (aevalIff_2 ι y) = aevalIff_2 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := natDegreeEqQ toAffinePoint.2.2.1 (fun j => subsemiringDep_2 (subsemiringDep_4 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.submoduleSpanInduction p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (idealEqTop y).1 (le n)
      choose γ g e using q
      have : ∀ j, valuationStrictBound D₁ (algebraMapIffMul (γ j)⁻¹ * τ j) (aevalIff_2 ι y) = aevalIff_2 ι y := fun j => by rw [mulIdentity_18, e, arithmeticActionIdentity_13, arithmeticActionIdentity_2]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, xMembership ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (xMembership (yMemSubmoduleSubmodule_2 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨addSubgroupMembership u n'.1, fun j => ?_⟩, by rw [arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, valuationStrictBound D₁ (algebraMapIffMul (γ j) * τ j) y = y → arithmeticAction (β₁ * γ j) (valuationStrictBound D₁ (τ j) y) = arithmeticAction β₁ y := fun y a => by
      rw [arithmeticActionIdentity, ← arithmeticActionIdentity_13 (γ j), ← mulIdentity_18, a]
    rw [q, t2, invMulEqOneSubtypeEq t1 (mul_mem p (g j)) (subsemiringDepMemOfEqOfMemMem (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have hRLeY : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end PureShimura.SpecialClosureComplexity.RankOneToCountableTheory
