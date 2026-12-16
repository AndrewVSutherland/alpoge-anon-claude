import P.PureShimuraVarieties.PolydiscPointCounting.Chart2
import P.PureShimuraVarieties.PolydiscPointCounting.AbsNeZeroEventuallyAll
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ArctanCastAdd
import P.PureShimuraVarieties.PolydiscPointCounting.QParamBij
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqAeval

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open PureShimura PureShimura.Dt Matrix MvPolynomial Complex Filter Topology PureShimuraBounds PureShimuraBounds.PolydiscPointCounting PureShimuraBounds.PolydiscPointCounting.PiNormLeIffOfNonnegAppendRightTheory
open SiegelOptimalBounds (StdElimCondition SubmoduleCardCondition_3)
open SiegelOptimalBounds.DeprecatedContDiffTheory (zGt addMem addMemNegMem addGt_21 addGtMul mulGt_10 sumGt_6 addGtMul_3 cardGtDet cardGtAdjugate addGt_29 casesOnInProof)
open PureShimuraBounds.PolydiscPointCounting.mvPolynomialInProof_1028 (submoduleAddSubmonoid hcoordEachInl dNotMemAdjoin filterInProof_5)
open PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory (BsImpl)

def subalgebraMatrix (D : Dt) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : MatrixMvPolynomialCondition D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → MatrixMvPolynomialCondition D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' submoduleInProof_39 a) ∧ (∀ z ∈ submoduleInProof_39 a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ SiegelModularVarieties.IdealIndRenameBindData (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 J)) z c b, R ≤ b → BsImpl L z b → SubmoduleCardCondition_3 L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    MaxSynthPendingDepthDifferentiableTheory.SubringPullCondition_3 (A 6 b) L' ∧ SubmoduleCardCondition_3 L' (c + 7) (A 6 b) ∧ (∀ i, StdElimCondition L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, StdElimCondition L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure submoduleResidueField {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 setInProof_7 c c', C 𝔉 c → (∀ y, setInProof_7 y → 𝔉 y) → c ≤ c' → C setInProof_7 c'
theorem matrixDim_5 {J : Type} [Fintype J] [DecidableEq J] {L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 J)} {c b b' : ℕ} (h : SubmoduleCardCondition_3 L c b) (l : b ≤ b') : SubmoduleCardCondition_3 L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : Dt} {a b r q R Z M c₀ : ℕ} {O : Set (MatrixMvPolynomialCondition D.n ℝ)} {ψ : MatrixMvPolynomialCondition D.n ℝ → V r}
  {G : MatrixMvPolynomialCondition D.n ℝ → matrixDim D.n q} {G' : MatrixMvPolynomialCondition D.n ℝ → matrixDim q D.n} {S₀ : PrimrecConstCondition q} {S₁ : matrixDim q D.n} {φ : V a → V r}

theorem addGt_156 (H : filterInProof_5) {J : Type} [Fintype J] [DecidableEq J] {L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 J)} {c : ℕ} (B : ContainsSpecialLinearImpl b) (n : D.n ≤ b)
    (no : MaxSynthPendingDepthDifferentiableTheory.SubringPullCondition_3 (A 3 b) L) (toSubringInProof : SubmoduleCardCondition_3 L c (A 3 b)) {P : (J → ℝ) → FlipCondition D.n ℂ} {y : (J → ℝ) → MatrixMvPolynomialCondition D.n ℝ} (w : ∀ i j, StdElimCondition L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.natDegreeNeEval_2 D.y₀ = P t ∧ submoduleAddSubmonoid (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ MaxSynthPendingDepthDifferentiableTheory.SubringPullCondition_3 (A 6 b) L' ∧ SubmoduleCardCondition_3 L' (c + 1) (A 6 b) ∧
      ∀ i, StdElimCondition L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := mvPolynomialInProof_1028.mvPolynomialEqAdjoin H D
  have valuationLtOne := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (dNotMemAdjoin (hcoordEachInl (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (valuationLtOne t).2
    rw [submoduleAddSubmonoid.eq H ((d3 _).1 (valuationLtOne t)) (s t).2, ← k, K.analyticAtGtPolynomial.2, (d1 v m).2.1]
  have w1Impl : ∀ i j, StdElimCondition L (A 3 b) fun t => AutomorphicForms.P.renameEqCoeff (D.natDegreeNeEval_2 D.y₀) (P t) i j := fun i j => addGt_21 (addMem
    (addGtMul_3 (addGtMul_3 (P := fun _ => D.natDegreeNeEval_2 D.y₀) (fun _ _ => zGt 0 _) w) (Q := fun _ => D.natDegreeNeEval_2 D.y₀) (fun _ _ => zGt 0 _) i j) (by omega)) (zGt _ _)
  have powBoundInProof_3 : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := ValInvImpTheory.evalGtIdentity B ((Fintype.card_fin _).trans_le (ValInvImpTheory.powIdentity_2 n)) le_rfl
  have a4Impl : A 3 b ≤ A 4 b := ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)
  have ackBound_2 : A 4 b + A 4 b ≤ A 5 b := ValInvImpTheory.ad B le_rfl le_rfl
  have ackBound_3 : 16 + A 5 b ≤ A 6 b := ValInvImpTheory.ad B (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl
  obtain ⟨L', l1, l2Impl, expLeNorm, logLeMul⟩ := addGt_29 SiegelOptimalBounds.BallEvalCondition_2.smoothIdealSubring SiegelOptimalBounds.BallEvalCondition_2.idealIffMono (B := A 6 b) (by omega) (by omega) (addMem (cardGtDet w1Impl) powBoundInProof_3)
    (fun t => (valuationLtOne t).1) (casesOnInProof no a4Impl) (matrixDim_5 toSubringInProof (by omega))
  refine ⟨L', l1, casesOnInProof expLeNorm (by omega), logLeMul, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * dNotMemAdjoin (hcoordEachInl (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact sumGt_6 _ fun p => mulGt_10 _ (addMem (addGtMul l2Impl (addMemNegMem l1 (addGtMul_3 w (cardGtAdjugate w1Impl) p.1 p.2))) (by omega))
theorem singleMulVecMulVec {y} {g : matrixDim D.n q} (m : y ∈ D.X) (f : dualNumber D S₀ S₁ y g) : submoduleAddSubmonoid (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.natDegreeNeEval_2 y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, AutomorphicForms.P.interIdentity m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : filterInProof_5) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (subInProof_6 : ForAllDataMatrixCondition_2) (natDegreeEqQ : SubringMatrixCondition_3) (un : MatrixAnalyticOnNhdCondition) (no : MvPolynomialMonicCondition_2) (rangeLeStar : PolydiscPointCounting.NumberFieldSubmoduleCondition) (logHeightBound : IsAlgClosedMvPolynomialCondition)
  {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (M3Impl : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : SubmoduleCompletionMvPolynomialData ζ F) (g : MatrixMvPolynomialMatrixZeroLocus D b)
include H ho subInProof_6 natDegreeEqQ un no rangeLeStar logHeightBound M0 M3Impl bs o g
section
variable (l : b ≤ R) (hZImpl : A 9 (F^[2] R) ≤ Z) (ac : castInProof_2 D M θ ζ b O ψ) (fr : frameInProof D M b O ψ G G' S₀ S₁)
include l hZImpl ac fr
theorem oneLeValuation (c : MatrixDimDimData ζ R 1000 φ) (mp : Set.MapsTo φ (RangeIsAlgClosedCondition 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.subMembership M, subalgebraMatrix D θ Z fun x => 𝔉 (arithmeticAction γ x)) ∧ ∀ x ∈ subalgebraInProof a, ∃ w ∈ O, 𝔉 w ∧ subringInProof_35 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.addBound_2 D
  have analyticAtGtPolynomial := c.1.analyticAtGtPolynomial
  have submoduleInProof_70 : ContainsSpecialLinearImpl R := le_trans g.smImpl.1 l
  have gp : ∀ k, ∀ x ∈ RangeIsAlgClosedCondition 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    subInProof_6 s ζ F R o submoduleInProof_70 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (analyticAtGtPolynomial x u) k) (c.1.elimMono k)
  have MvPolynomialTotalDegreeCondition_18 : R ≤ F^[2] R := ackBound_7 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp MvPolynomialTotalDegreeCondition_18 hZImpl
  obtain ⟨⟨constantSizeCInProof, -, m, matrixInProof_60, f, oneLtValuation, elimMono, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ContainsSpecialLinearImpl S := le_trans submoduleInProof_70 MvPolynomialTotalDegreeCondition_18
  have matrixOfApply := l.trans MvPolynomialTotalDegreeCondition_18
  have boxSubmoduleZMod := g.smImpl.2.1.trans matrixOfApply
  have oneMemPow : (1 : V a) ∈ subalgebraInProof a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (subalgebraInclusion (by norm_num) oneMemPow)
  obtain ⟨γ, hγ, cardInProof_147⟩ := ac.isOpenMemTarget y₀ u₀
  obtain ⟨y, T, p, y0Impl, e⟩ := natDegreeEqQ D M κ θ 𝒯 M0 M3Impl bs s ζ b r O ψ a φ ac analyticAtGtPolynomial mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (subalgebraInclusion (by norm_num) oneMemPow)
    have := addLeExp_2 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.evalGtIdentity B (j := 0) (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl)) (ValInvImpTheory.powIdentity_2 matrixOfApply)) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.powIdentity_2 le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact y0Impl ▸ cardInProof_147.trans this
  obtain ⟨N, nlImpl, hT, gy⟩ := un D M (A 3 S) a y T (leTransCastLe_2 g (ValInvImpTheory.powIdentity_2 matrixOfApply)) (ValInvImpTheory.powIdentity_2 (constantSizeCInProof.trans MvPolynomialTotalDegreeCondition_18)) p n0
  rw [ValInvImpTheory.addIdentity_4] at nlImpl hT gy
  have hψ : ∀ z ∈ matrixInProof_55 (3 / 4) a, ∀ k, ψ (y z) k = f (eeImpl z) (ι k) := fun z u k => (congrFun (e z (linearIndependentIff u)).2 k).trans (hι k _ (mapsToMatrix u))
  have minpolyIdentity : distLeAdd (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => AutomorphicForms.adjoinEqA D (T j) :=
    traceEndInlInjective K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ comapIdentityEqZero_4 (nlImpl.2.2 j j j).2, impCastLe (hT j).2 (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))⟩)
      ⟨ValInvImpTheory.powIdentity_2 (constantSizeCInProof.trans MvPolynomialTotalDegreeCondition_18), ValInvImpTheory.powIdentity_2 boxSubmoduleZMod, ValInvImpTheory.powIdentity_2 (fr.differentiableAtGtTop.1.trans matrixOfApply)⟩ fun z u v =>
      addLeExp_2 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => addNonneg_3 u j) (ValInvImpTheory.coeffEqSupport B (by decide))
        ((gy z u).trans (normLeExp_9 u v (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)) (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl)) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (linearIndependentIff u)).2 ▸
          xLeExp u (gp k _ (expNeZeroExpIdentityMem u)) (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18)))
        (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl)) (ValInvImpTheory.powIdentity_2 matrixOfApply)) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))
  have fl : ∀ z ∈ matrixInProof_55 (3 / 4) a, dualNumber D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (linearIndependentIff u)).1).2
  obtain ⟨psImpl, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (leTransCastLe_2 g (ValInvImpTheory.powIdentity_2 matrixOfApply)) p (n0.trans (Nat.cast_le.2 (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))) nlImpl
    (fun j => (hT j).1) minpolyIdentity fl
  obtain ⟨Γ, hHasStrictFDerivAtGt, hΓ⟩ := fr.idealIdentity
  rw [ValInvImpTheory.addIdentity_4] at hn
  obtain ⟨ι₀, h₀⟩ := ac.polynomialMvPolynomial
  have NumberFieldSubalgebraCondition : S ≤ Z := (ValInvImpTheory.powIdentity_2 le_rfl).trans hZImpl
  refine ⟨(· ∈ y '' submoduleInProof_39 a), fun δ hδ => ?_, fun x u => ?_⟩
  · have auImpl : ArithmeticActionCondition_2 D.L D.y₀ δ⁻¹ := (((PureShimura.L.canonicalHeights D M).1 _).1 (inv_mem hδ)).1
    have gMemIdeal := fun z (u : z ∈ submoduleInProof_39 a) => p.2.1 (linearIndependentIff (powBoundCastInjective u))
    refine ⟨a, (constantSizeCInProof.trans MvPolynomialTotalDegreeCondition_18).trans NumberFieldSubalgebraCondition, fun z => arithmeticAction δ⁻¹ (y z), fun z i => f (eeImpl z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (arithmeticAction δ⁻¹) k).trans (ExistsLtCardFiberOfNsmulLtCardOfTheory.bkImpl δ x)⟩, fun z u => ⟨TorCondition.aevalMemO auImpl (gMemIdeal z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((oneLtValuation.1 _ (mapsToMatrix (powBoundCastInjective u))).comp (analyticAtInProof_18 z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb elimInProof_5 toSubringInProof => ?_⟩
    · obtain ⟨χ, k1Impl, k2Impl⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ auImpl)).2.1
      exact analyticAtGt_38 K p (linearIndependentIff (powBoundCastInjective u)) (g := fun x => D.co D.y₀ (arithmeticAction δ⁻¹ x) i) ⟨χ, k1Impl _ ⟨_, gMemIdeal z u, rfl⟩, eventually_mem_nhdsWithin.mono k2Impl⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (linearIndependentIff (powBoundCastInjective u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (gMemIdeal z u) _ (TorCondition.aevalMemO auImpl (gMemIdeal z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (powBoundCastInjective u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((valueNeZero_13 (analyticAtGtPolynomial _ (mapsToMatrix (powBoundCastInjective u))).differentiableAt (im _ (mapsToMatrix (powBoundCastInjective u))) (φ (eeImpl z))).and
        (nhdsWithin_le_nhds (isOpenMatrix_2.mem_nhds (linearIndependentIff (powBoundCastInjective u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, ExistsLtCardFiberOfNsmulLtCardOfTheory.inj _ h, (e z (linearIndependentIff (powBoundCastInjective u))).2]
    · have CoeffConstantZeroCondition := NumberFieldSubalgebraCondition.trans hb
      obtain ⟨L₁, l1, l2Impl, expLeNorm, logLeMul, addBound_3⟩ := LtAckRightAckMonoRightTheory.sMemEval SiegelOptimalBounds.BallEvalCondition_2.smoothIdealSubring SiegelOptimalBounds.BallEvalCondition_2.cardCondition_17 SiegelOptimalBounds.BallEvalCondition_2.idealIffMono logHeightBound elimInProof_5 (matrixDim_5 toSubringInProof (ValInvImpTheory.powIdentity_2 le_rfl))
        le_rfl (κ := isKillingDistinct D.L ℂ) (le_trans B CoeffConstantZeroCondition) ((matrixInProof_60.trans MvPolynomialTotalDegreeCondition_18).trans CoeffConstantZeroCondition) (oneLtValuation.mono (MvPolynomialTotalDegreeCondition_18.trans CoeffConstantZeroCondition) subset_rfl)
        (fun i => (elimMono i).mono (MvPolynomialTotalDegreeCondition_18.trans CoeffConstantZeroCondition) subset_rfl fun _ _ => rfl) (LtAckRightAckMonoRightTheory.castLeDim minpolyIdentity (hZImpl.trans hb))
        (appendGt K p (fun z u => (e z u).1) fr oneLtValuation hψ (((ValInvImpTheory.ad B (ValInvImpTheory.ad B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18)) (ValInvImpTheory.powIdentity_2 matrixOfApply)).trans hZImpl).trans hb))
        (PureShimura.L.detNeZero D.mem) fun i k => ((valuationSubringInProof.aevalEqEval (u := fun z => ψ (y z)) (hHasStrictFDerivAtGt i k) fun t => valuationSubringInProof.totalDegreeEqC ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (matrixOfApply.trans CoeffConstantZeroCondition))).congr fun z u => congrFun₂ (hΓ _ (e z (linearIndependentIff u)).1) i k
      obtain ⟨L', k1Impl, k2Impl, k3, k4⟩ := addGt_156 H (le_trans B CoeffConstantZeroCondition) (boxSubmoduleZMod.trans CoeffConstantZeroCondition) l2Impl expLeNorm (P := fun t => AutomorphicForms.adjoinEqA D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => arithmeticAction δ⁻¹ (y (z t))) (fun i j => addMem (addGtMul_3 (P := fun _ => AutomorphicForms.adjoinEqA D δ⁻¹) (fun _ _ => zGt 0 _)
          (addGtMul_3 addBound_3 (Q := fun _ => S₁) fun _ _ => zGt 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (powBoundCastInjective (elimInProof_5.powBoundCastInjective t))).1], (singleMulVecMulVec (gMemIdeal _ (elimInProof_5.powBoundCastInjective t)) (fl _ (powBoundCastInjective (elimInProof_5.powBoundCastInjective t)))).algebraicIndependentEqZero
          (AutomorphicForms.P.mulEqArithmeticAction auImpl).1 ((AutomorphicForms.P.mulEqArithmeticAction auImpl).2.2 _ (gMemIdeal _ (elimInProof_5.powBoundCastInjective t)))⟩
      exact ⟨L', fun u m => k1Impl u (l1 u m), k2Impl, k3, fun i => addMem (addMemNegMem k1Impl (logLeMul _)) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)), k4⟩
  · obtain ⟨z, hz, rfl⟩ := xIdentity_78 u
    have subringInProof_19 : z ∈ submoduleInProof_39 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, casesZero, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := rangeLeStar D _ a N (leTransCastLe_2 g (ValInvImpTheory.powIdentity_2 matrixOfApply)) (subringMonoMemPts nlImpl (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))) psImpl (fun j => (z j).im) (fun j => (hz j).2) x hx casesZero _ tr
    rw [ValInvImpTheory.addIdentity_4] at this
    exact ⟨y z, (e z (linearIndependentIff (powBoundCastInjective subringInProof_19))).1, ⟨z, subringInProof_19, rfl⟩, this, (e z (linearIndependentIff (powBoundCastInjective subringInProof_19))).2⟩

theorem chartImpl {C} (cl : submoduleResidueField C) (ce : ∀ 𝔉, subalgebraMatrix D θ Z 𝔉 → C 𝔉 c₀) (comapIffValuation : MvPolynomialSubmoduleSubgroupData ζ R (Set.univ : Set (V r)) (DifferentiableExpCondition_2 ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.subMembership M, C (fun x => 𝔉 (arithmeticAction γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.subMembership M, 𝔉 (arithmeticAction γ x) ∧ subringInProof_35 (A 8 (F^[2] R)) (arithmeticAction γ x) := by
  obtain ⟨N, hN, a, φ, c, comapIffValuation⟩ := comapIffValuation
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.subMembership M, C (fun x => 𝔉 (arithmeticAction γ x)) c₀) ∧
      ∀ x ∈ subalgebraInProof (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ subringInProof_35 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ subalgebraInProof (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ RangeIsAlgClosedCondition 1000 (a i) := subalgebraInclusion (by norm_num) u
      exact (oneLeValuation H ho subInProof_6 natDegreeEqQ un no rangeLeStar logHeightBound M0 M3Impl bs o g l hZImpl ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := comapIffValuation (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.polynomialMvPolynomial
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', hValueNonneg_32, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero hValueNonneg_32 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem valuationIdentity_6 (ce : ContainsSpecialLinearUnivCondition) (sg : LinearMapRangeCondition) (al : InsertRangeCondition D M θ ζ b) {C} (cc : submoduleResidueField C) (hZImpl : mvPolynomialPolynomial (casesZero F) b ≤ Z) (hc : ∀ 𝔉, subalgebraMatrix D θ Z 𝔉 → C 𝔉 c₀) :
    C (mvPowerSeries D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, comapIffValuation, h⟩ := al
  have B := g.smImpl.1
  have l : b ≤ F^[115 * b] b := ackBound_7 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ mvPolynomialPolynomial (casesZero F) b := by
    have b2Impl : b + b ≤ casesZero F b := ((ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.powIdentity_2 le_rfl)).trans (o.grImpl.le b)).trans (ackBound_7 o (j := 1) (k := 99) (by decide) b)
    have b1Impl : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (k := 9 + 9) (by decide)).trans (ValInvImpTheory.addIdentity_4.ge.trans ((o.grImpl.le _).trans (o.grImpl.mono (o.grImpl.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, PureShimuraBounds.mvPolynomialPolynomial]
    generalize casesZero F b = t at b2Impl
    rw [casesZero, ← Function.iterate_mul]
    exact ackBound_7 o (by omega) b
  have cl : ∀ r ≤ b, MvPolynomialSubmoduleSubgroupData ζ (F^[115 * b] b) (Set.univ : Set (V r)) (DifferentiableExpCondition_2 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (ackBound_7 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans hZImpl
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.subMembership M, C (fun x => 𝔉 (arithmeticAction γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.subMembership M, 𝔉 (arithmeticAction γ x) ∧ subringInProof_35 (A 8 (F^[2] R)) (arithmeticAction γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    chartImpl H ho subInProof_6 natDegreeEqQ un no rangeLeStar logHeightBound M0 M3Impl bs o g l ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have MvPolynomialTotalDegreeCondition_18 : R ≤ F^[2] R := ackBound_7 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' MvPolynomialTotalDegreeCondition_18
  have matrixOfApply : b ≤ A 8 S := ValInvImpTheory.powIdentity_2 (l.trans MvPolynomialTotalDegreeCondition_18)
  have IsStrictTotalOrderCondition : ContainsSpecialLinearImpl (A 8 S) := le_trans B matrixOfApply
  have hMulEqLeTrans := g.smImpl.2.1.trans matrixOfApply
  obtain ⟨Γ, submonoidInProof, G2⟩ := AppendBijTheory.cardIff D.n (AckLeAckLtAckRightTheory.finrankEqSubmodule^[10] (A 2 (A 8 S)))
  have hCardEqSubmonoid : Γ.card ≤ Z := (submonoidInProof.trans (ExistsLtCardFiberOfNsmulLtCardOfTheory.addBound_2 ((ValInvImpTheory.powIdentity_2 hMulEqLeTrans).trans (AckLeAckLtAckRightTheory.xLePow_2 10 _)))).trans ((Function.iterate_add_apply AckLeAckLtAckRightTheory.finrankEqSubmodule 2 10 _).ge.trans
    ((AckLeAckLtAckRightTheory.powBoundUnfold (IsStrictTotalOrderCondition.trans (ValInvImpTheory.powIdentity_2 le_rfl)) (by decide)).trans ((ValInvImpTheory.addIdentity_4.trans ValInvImpTheory.addIdentity_4).le.trans ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans L))))
  have BijectiveFderivCondition : R ≤ Z := (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.subMembership M)) (fun γ x => ∃ O, 𝔉 O (arithmeticAction γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans BijectiveFderivCondition))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans hCardEqSubmonoid))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := comapIffValuation x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (ExistsLtCardFiberOfNsmulLtCardOfTheory.small sg IsStrictTotalOrderCondition hMulEqLeTrans (impCastLe p1 matrixOfApply) (((PureShimura.L.canonicalHeights D M).1 _).1 hγ).1 (impMulLeMulOfNonnegRight p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 matrixOfApply))) p'), hγ⟩⟩, _, p⟩
end
end MixedShimuraBounds.C
