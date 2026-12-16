import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ContDiffAt
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpSynthInstance3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix Filter Topology W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A
open MvPolynomial (eval X aeval)
open SiegelModularVarieties (Pt matrixSymplecticGroup pNeEval matrixInProof_37 grpOver zmultiplesInProof spanBound IdealIndRenameBindData toLexInProof)
open W (matrixInProof_6 subgroupRingAut IsStarProjectionCondition Int existsFderivContDiff PrimeMatrixCondition)
open AutomorphicForms (cardEqT adjoinEqA)
open AlgebraicCoordinates (mvPolynomialEqAeval submoduleInProof)
open AlgebraicCoordinates.K (subalgebraInProof_5)
open H (valuePos_19)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff subgroupEquiv_2)
theorem normIffMulPos (boundedDegreePolynomial : PureShimuraBounds.SizeBounds.SubringBaseCondition) (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (lw : PureShimuraBounds.SizeBounds.EtaleCoordinatesIsOpenCondition) (fl : SiegelModularVarieties.IdealMvPolynomialCondition_4) (addBound_3 : F.LieSubmoduleCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (mu : MvPolynomialSubringCondition_5) (submoduleEqM : MvPolynomialTopCondition_31) (normIff : MvPolynomialSubringCondition_7) (fg : FixedLocusForms.SubringCondition_3)
    (detMatrix : MatrixSubringCondition_2) (bp : MvPolynomialTopCondition_35) (pr : ClosureRangeCondition) : MvPolynomialSubringCondition_12 := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, prodEqMul, normIff⟩ := normIff g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 natDegreeBound D r τ B q p b 𝒥 Γ Y d b0Impl p0 s h polynomialMvPolynomial submoduleInProof_8 L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd natDegreeBound
  replace normIff := normIff M M0 (dvd_of_mul_left_dvd natDegreeBound) D r τ B q
  obtain ⟨finiteSet_3, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, b1Impl⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, b2Impl⟩ := id L'
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := coreConditionEqArithmeticAction submoduleEqM s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := infLeLeftPosOfNeZero L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, SubgroupEquivSubmoduleCondition D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => spanBoundArithmeticAction h polynomialMvPolynomial L' n0 submoduleInProof_8 (L.1 a.1)
    (((SiegelModularVarieties.submoduleMatrix_24 g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => minpolySeparable h polynomialMvPolynomial L' n0 submoduleInProof_8 (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have b3Impl := fun k f (a : D.subringInProof_4 3 (p * k) f) => (normIff p b 𝒥 s h polynomialMvPolynomial).2 _ 1 k f ⟨le_rfl, by simp⟩ (arithmeticActionIff.2 a)
  have elimBound_2 := fun y => elimBound_2 h polynomialMvPolynomial (y := y)
  have fn := fun k f γ y (v : SubgroupEquivSubmoduleCondition D p b τ 𝒥 (M * (3 * d)) γ) => v.instMulIdentityCard h polynomialMvPolynomial (k := k) (f := f) (y := y) L.1
  have isRegularInProof : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖spanBound (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (spanBound (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = arithmeticAction γ y' := fun T t ε e0 => by
    obtain ⟨K₀, k1Impl, k2Impl, k3⟩ := SiegelModularVarieties.hnormalHc g _ 𝒯 L' ε e0
    obtain ⟨ρ, k4⟩ := k2Impl.exists_bound_of_continuousOn (f := isUnitIffEval M) (((((continuousOn_pi.2 fun i => (b1Impl.differentiableAtGtTop i).continuousOn :
      ContinuousOn (spanBound M) (pNeEval g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono k1Impl)
    refine (arithmeticActionIdentity_73 h polynomialMvPolynomial bp pr s c p0 L₂ b3Impl ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := k3 T t _ (singleInProof_4 h m) (by simpa only [map_prod, MvPolynomial.eval_X, SiegelModularVarieties.aevalIdentity_3] using l)
    rw [e, arithmeticActionEqNorm L₀ δ (k1Impl o)]
    exact (le_abs_self _).trans (k4 σ o)
  have hz : ∀ i, D.OpensDifferentiableAtToMulData fun y => spanBound (M * (3 * d)) (τ y) i := fun i => matrixAIdentityGt h polynomialMvPolynomial (u := (spanBound _ · i)) (b2Impl.differentiableAtGtTop i)
  have nz : ∀ y ∈ D.X, spanBound (M * (3 * d)) (τ y) ≠ 0 := fun y m => (SiegelModularVarieties.submoduleMatrix_24 g _ 𝒯 L').2.2.2.1 _ (singleInProof_4 h m)
  have xiImpl : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (spanBound (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using b2Impl.aevalIdentity_3 _ (singleInProof_4 h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [b2Impl.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (SiegelModularVarieties.hmapsMapsTo g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact singleInProof_4 h (c.mem _ a).1)
    (aIdentity_15 h c (fun i j => matrixAIdentityGt h polynomialMvPolynomial (u := (· i j)) (by unfold SiegelModularVarieties.DifferentiableOnMatrixCondition; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have starIdentity_2 : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → mvPowerSeries_2 D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (spanBound (M * (3 * d)) (τ y)) P := fun j P a => arithmeticActionIff.2 ⟨(normIff _ _ _ s h (yMemMatrix polynomialMvPolynomial j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, SubringMvPolynomialCarrier.mvPolynomialIdentity_11 a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, mvPowerSeries_2 D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => spanBound (M * (3 * d)) (τ y) :=
    fun k f a => univGtPow (up n0) elimBound_2 (by
      simp only [spanBoundIdentity_5]
      exact (fg D _ _ p _ (fderivEqAdd D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, spanBoundIdentity_5, fderivEqAdd] using starIdentity_2 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) b3Impl).2 Γ Y k f L a)
  have ir := FixedLocusForms.ModCastBetaReduceTheory.vanishingIdealEqIdeal addBound_3 D
  obtain ⟨Δ, hd⟩ := existsDetMatrixNeIff detMatrix s ir L₂ (mul_pos two_pos b0Impl) p0 hz (nz _ AutomorphicForms.P.mvPolynomialEqSum) elimBound_2 starIdentity_2
  intro z
  have genIdentity : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.OpensDifferentiableAtToMulData (u · o)) →
      IsDomain (subringPadicAlgCl D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, HasDerivAtCondition D.X u ι y fun v => mvPolynomialEqAeval D β (cd y + v) := fun w u ι e a =>
    ⟨isDomainInProof (fun _ _ P P' _ _ o => ir _ _ (AlgebraicCoordinates.K.analyticOnNhdGtEval (RingHom.id ℂ) a P) (AlgebraicCoordinates.K.analyticOnNhdGtEval (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, AutomorphicForms.P.mvPolynomialEqSum⟩, continuousOn_pi.2 fun o => c.mvPolynomialEqSubtype (a o), fun y m =>
      have o : cd y + 0 ∈ submoduleInProof D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.analyticAtGtPolynomial (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := xiImpl y m
    obtain ⟨_, isUnitComap, ch⟩ := genIdentity 1 z id (fun _ => rfl) hz
    have primrecGtEncode : PrImpl D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (isRegularInProof T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, continuousLinearMapInProof, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ continuousLinearMapInProof.trans (matrixIdentity_473 (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← SubringMvPolynomialCarrier.evalIdentity_67]
    refine analyticAtEqInjective isUnitComap nz (hh T t) primrecGtEncode (inlMemCone (ι := id) (fun _ => rfl) isUnitComap nz (hh T t) primrecGtEncode fl (by positivity) hd (fun T _ => AlgebraicCoordinates.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have continuousLinearMapInProof := fun y => AutomorphicForms.P.arithmeticActionMembership (y := y) (subgroupEquiv_2 (L.1 g1))
    refine ⟨fun v => cd (arithmeticAction γ v) - cd (arithmeticAction γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn continuousLinearMapInProof x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (continuousLinearMapInProof v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := xiImpl _ AutomorphicForms.P.mvPolynomialEqSum
  obtain ⟨u, e1, e2⟩ : ∃ u : MatrixMvPolynomialCondition D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have e3Impl := fun y => (congrFun e2 y).symm
  obtain ⟨_, isUnitComap, ch⟩ := genIdentity (valuationSubringInProof_3 (2 * b * k)) u some e3Impl fun o => o.rec (e1 ▸ AutomorphicForms.P.powGt (arithmeticActionIff.1 a).1.1 polynomialMvPolynomial.differentiableAtGtTop.1 elimBound_2 k) fun i =>
    (funext fun y => congrFun (e3Impl y) i : (u · (some i)) = _) ▸ hz i
  have pi := matrixIdentity_473 (w := valuationSubringInProof_3 (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, SubgroupEquivSubmoduleCondition D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (arithmeticAction γ y) = matrixInProof_9 (valuationSubringInProof_3 (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((e3Impl _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (e3Impl y))).symm)))
  have all : ∀ T, W.LtPowSelfAddOneLeExpTheory.submoduleResidueField T → (∀ i, polynomialMvPolynomial_6 D.X (valuationSubringInProof_3 (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => AlgebraicCoordinates.A.gen T fun i =>
    i.rec (tMembership_2 (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (e3Impl y).trans_ne (nz y m)
  have singleMembership := inlMemCone (w := valuationSubringInProof_3 (2 * b * k)) (ι := some) (fun _ => rfl) isUnitComap nu (hh T t) (fun ε e0 => (isRegularInProof T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [e3Impl] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => TotalDegreeTopCondition D.X 1 z (existsFderivContDiff D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← e3Impl]
  refine isHomogeneousEqEval all AutomorphicForms.P.mvPolynomialEqSum (by rwa [e3Impl]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := singleMembership x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [SubringMvPolynomialCarrier.mvPolynomialIdentity_11 (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← e3Impl, ← e3Impl, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, continuousLinearMapInProof⟩ := mu γ g1 g2 y m
  rw [continuousLinearMapInProof, pi, smul_smul] at e
  funext o
  rw [continuousLinearMapInProof, matrixInProof_9, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end PureShimura.InvariantKernel.U
