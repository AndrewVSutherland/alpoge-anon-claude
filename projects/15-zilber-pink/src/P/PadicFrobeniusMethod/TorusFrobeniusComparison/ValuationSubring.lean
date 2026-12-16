import P.PadicFrobeniusMethod.TorusFrobeniusComparison.ValuationSubring2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.MatrixGtPolynomial
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : FlipCondition n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : HasDerivAtCondition n m R} {U J : PadEtaleLamMvPolynomialMvPowerData p W m}
theorem valuationSubringInProof_85 (h : ChevalleyGroups.MvPolynomialTopCondition_3) (h' : ChevalleyGroups.MvPolynomialTopCondition_36) (ex : SubmonoidSubmoduleCondition) (el : IdealIsAdicCompleteCondition) (toAffinePoint : PrimeMatrixCondition) (cl : MvPolynomialTopCondition_16) (e1 : ProdSymCondition) (e3Impl : IsHausdorffCondition) (fb : MvPolynomialTopCondition_2) : MvPolynomialTopCondition_137 :=
    fun n l H s => by
  obtain ⟨c, c0, κ, natDegreeEqQ⟩ := matrixGtPolynomial_2 h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U valuationSubringInProof_3 hCardIdentity_7 I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, idealMemSpanSingleton⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, oneIdentity_15 σ⟩, idealMemSpanSingleton⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U valuationSubringInProof_3 hCardIdentity_7).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], IsRegularIsAdicCompleteCondition p T → StdIsUnitSepData H T := fun P => (κ.existsIsUnitFactorial _ (isUnitFactorial_2 hp hc (arithmeticEqMvPolynomial P))).1
  obtain ⟨u, auImpl, -, hDLeG⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := existsAddSubgroupSubalgebra ex el hp hc κ natDegreeEqQ U.pad I.ok.1.pad.2 auImpl (hu u hDLeG) k
  let V : PadEtaleLamMvPolynomialMvPowerData p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ ringHomEtale U.etaleLam b.etaleLam⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V valuationSubringInProof_3
  obtain ⟨η, hNormEqBy, hη⟩ := traceLeCard hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, injectiveIdentity, mulBoundInProof, ub⟩ := loc η
  have hm' : MvPolynomialIsHomogeneousCondition U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have twoInProof_3 : I'.c.φ.comp π = π.comp ψ := zIdentityRingHomEq el hp b.pad b.etaleLam J.pad b.natDegreeEqQ I'.ok.1.pad.2 b.mvPolynomialNeAeval φ'
  have integrableGt : SubalgebraSubringCondition H (g.map π) := ⟨mapMatrixInProof_2 b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := aevalIdentity_55 twoInProof_3 b.eq
  obtain ⟨I₁, x₁, e₁⟩ := fieldIdentity e3Impl valuationSubringInProof_3 (γ J.pad) w I' (aevalIdentity_7 (aevalIdentity_7 auImpl i) π) (by rw [G', hDLeG, Matrix.map_mul, derivationSubmoduleIdentity]; rfl)
    (aevalIdentity_7 b.aut π) integrableGt sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (toAlgebraSpan π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f hSubalgebraIdentity_8 subringInProof_505 ⟨v, avImpl, pMemIdeal, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := injectiveIdentity y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π hNormEqBy).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := mulBoundInProof (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U valuationSubringInProof_3).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := polynomialEqEval Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.surjectiveMulVec F f z
    have := primrecGtEncode z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := analyticAtGtDet (aevalIdentity_7 (topIff_2.2 hSubalgebraIdentity_8.1) φ)
    have subIffAsIdeal := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ mulEqSubmodule (insertDistinct (kerRange subringInProof_505 φ) d)
      (cm ▸ mulEqSubmodule (mulEqSubmodule derivationSubmodule_4 (derivationSubmoduleDiagonal avImpl)) subringInProof_505))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (ringHomCompAssoc_3 f₀ y subIffAsIdeal)
    have subIdentity_4 := aevalIdentityMembership I.fr.1 y
    have de := analyticAtGtDet (topIff_2.2 subIdentity_4.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', SubalgebraSubringCondition H θ' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, subalgebraInProof_30 hSubalgebraIdentity_8 (subalgebraInProof_39 (γ P) subIdentity_4),
      mulEqSubmodule subringInProof_505 (insertDistinct (kerRange I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : CommuteIsHomogeneousCondition φ (derivationSubmodule p H μ A * u.map y) (derivationSubmodule p H μ A * v) θ := gIdentity_4 de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← matrixDFunLikeEq subIffAsIdeal.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, hDLeG, Matrix.map_mul, Matrix.map_mul, derivationSubmoduleIdentity, mul_assoc (θ.map φ)])
    have hSubalgebraEqAevalIdentity : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) θ := ⟨i'.1, subalgebraEvalGt w P (aevalIdentity_7 auImpl y) avImpl f' c₁⟩
    rw [CommuteIsHomogeneousCondition, ← mul_assoc, ← derivationSubmoduleIdentity_4 (aevalIdentity_7 hSubalgebraEqAevalIdentity φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, z2Impl⟩, elimMvPolynomial⟩ := b.un A φ y θ P l subIffAsIdeal.symm hSubalgebraEqAevalIdentity idealMemSpanSingleton (by
      rw [← gIdentity_3 P.1 c₁]; simpa only [one_mul] using mulEqLinearMap pMemIdeal (spanIffG_3 (g := θ)))
    obtain ⟨t, rfl, submoduleInProof_36⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := polynomialEqEval M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (mMembership P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (matrixSubEqZeroEq z2Impl p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact mulEqLinearMap z2Impl spanIffG_3⟩, fun t' ⟨y1Impl, y2⟩ => submoduleInProof_36 _ (elimMvPolynomial _ ⟨y1Impl, ?_⟩)⟩
    rw [ev, y1Impl] at y2
    exact mulNonsingInvCancelRightMatrix de y2
  · obtain ⟨f, hf, t⟩ := starIdentity el toAffinePoint hc κ valuationSubringInProof_3 σ ((e3Impl p W m U valuationSubringInProof_3).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (aevalIdentity_7 b.aut π) integrableGt sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact mulEqLinearMap t spanIffG_3⟩
end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
