import P.PadicFrobeniusMethod.TorusFrobeniusComparison.RelativeInequalityAt
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MvPolynomialTopCondition2
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices PadicFrobenius.K PadicFrobenius.X GMemOfEqOfMemTheory IsLocalRing
open EpsPadTheory (spanIff_2 spanIffG_2 spanIffG gInProof_2 spanIffMapMul_2 spanIffMapMul derivationSubmodule_2 aevalIdentitySumIdentityMap idealEqTop)
open Lie (IsUnitCondition)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank Over)
open ChevalleyGroups (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p}
theorem MatrixLogIsOfFinAddOrderCondition.submoduleIffSubmoduleSubgroup (κ : MatrixLogIsOfFinAddOrderCondition e) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) {F t S α L} {a : MvPolynomialTotalDegreeCondition e L} {ξ y E} {ε : submoduleSystemCoprime e} (f : Et e F) (ht : t ∈ T e.H ⊤)
    (al : matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.subringInProof_3 ξ y E) (b : IsUnitCondition e.H.L ε) (u : padicIntDistinct e ε * E * idealEqFinrank α = t * padicIntDistinct e F) : SubalgebraSubringCondition e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.mulIdentity_412 topEquivFin e (B.submoduleIff_12.1 (B.aMemSubmonoid_2 κ.submoduleSubgroup matrixMvPolynomial arithmeticActionIdentity_3 (matrixMemSubgroupZMod h) (q := ⟨⟨3, Nat.prime_three⟩, κ.submoduleSubgroup.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← matrixIdentity_22]
      exact matrixInProof_124 e.addGtCard.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.addBound (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.withLpEqStar _ a ha _ _ E o
  have : padicIntDistinct e ε * g₁ = t * g₀⁻¹ := overEqLift o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (isUnitDet (κ.submoduleCompletionEval.lieInProof_4 m₀).1)]
    rfl)
  refine κ.matrixFull (κ.detLog b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (padicIntDistinct e ε) (isUnitDet (κ.submoduleCompletionEval.lieInProof_4 m₁).1), this]
  exact mul_mem (mul_mem (ChevalleyGroups.gMembership ht) (emptyMembership κ.submoduleCompletionEval m₀)) (emptyMembership κ.submoduleCompletionEval m₁)
def elimBoundZMod {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {X : Prop} {S : MulIdentityMvPolynomialCondition} (_ : X = ExponentiationCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) S) (e : padicAlgCl D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : MvPolynomialTotalDegreeCondition e (3 * M)} {φ : a.R →+* a.R} {U J : supportSup e} {S : CoeffConstantZeroCondition D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : FlipCondition e.s.N ℂ}
  {y : MatrixMvPolynomialCondition D.n ℝ} {E : subringInProof_4 e} {P : submoduleSystemCoprime e}
namespace MatrixLogIsOfFinAddOrderCondition
variable (κ : MatrixLogIsOfFinAddOrderCondition e)
include κ
theorem coprimeMatrix_4 (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (nb : elimBoundZMod (rfl : MvPolynomialTopCondition_19 = ExponentiationCondition (naturalInProof_36 := _) (Sₜ := _) _) e) (f : Et e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : SubmoduleMatrixCondition e (t₀ * padicIntDistinct e F)) (countableMvPolynomial : M.Coprime p) (ha : a ∈ e.𝒜 _) (natDegreeEqQ : matrixInProof_3.Lift a φ) (rk : matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ e.𝔱 S)
    (hy : y ∈ D.submoduleSubmodule S D.y₀) {x₀} (o : a.subringInProof_3 (e.ι.comp x₀) y E) (hP : MatrixLiftCondition e a e.toRingHomSubtype x₀ P) (mvPolynomialPowerSeries : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ P) (k : ℕ) :
    ∃ (U J : supportSup e) (I : subringMvPowerSeries_4 a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.mvPowerSeries_2, InjectiveRangeCondition_2 I ϖ x ∧ mulIdentity a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ submoduleDep_5 I S (t₀ * padicIntDistinct e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := valuationSubringInProof_3 κ.elimBound e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, toNNRealSubmodule⟩ := nb M countableMvPolynomial a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.pW.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, hIsUnitIdentity_4, -, -, un⟩ := (mvPolynomialSubring p _ _ U₀ w).2.2.2.2.1 (coeffEqSum e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.pW.2 (mapDetIsRegularEq y₁ ▸ EpsPadTheory.isUnitInProof_15 w.1 κ.pW κ.subInProof_7 (submoduleInProof_18.phiReplace e ha natDegreeEqQ) (κ.submodulePhiReplace ha κ.pW κ.liftInProof hP natDegreeEqQ)
    (isUnitInProof_4 (finsuppLeN e.tosubmoduleInProof_7) κ.pW.1 (κ.submoduleInProof_116 ha κ.pW κ.liftInProof hP) mvPolynomialPowerSeries))
  have pull : ∀ {U V : supportSup e} {x π}, mulIdentity a U x → MvPolynomialIsHomogeneousCondition U V π → mulIdentity a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.jjImpl z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.mvPowerSeries_2 := (hm.jjImpl y₀).symm.trans s₁
  obtain ⟨-, totalDegreeIffEval, existsSubalgebraIsAlgebraic⟩ := toNNRealSubmodule U _ n₁
  obtain ⟨J, I, ϖ, existsSubalgebraIsAlgebraic⟩ := existsSubalgebraIsAlgebraic φ k natDegreeEqQ (mapDetIsRegularEq π₁ ▸ hIsUnitIdentity_4 :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ totalDegreeIffEval existsSubalgebraIsAlgebraic ⊢
  have ixImpl := existsSubalgebraIsAlgebraic.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := comapSubmoduleIdentity_7 w mvPolynomialSubring e3Impl el existsSubalgebraIsAlgebraic.hm.1 existsSubalgebraIsAlgebraic.hm.2.2.1 (𝒪 := submoduleDep_5 I S (t₀ * padicIntDistinct e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, padicAlgCl_2, o', valuationEqOne_12⟩ := totalDegreeIffEval S (.inr rk) y₀ s₀ y hy E b o (isUnitInProof_3 w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, f3Impl, f4, f5⟩ := r.2 M countableMvPolynomial a ha α _ E' (submoduleSystem_6 al) o'
    obtain ⟨z₁, s, rfl⟩ := EpsPadTheory.yIdentity_15 el eps (κ.elimBound.2 p e.toLoc).2.2.1 w mvPolynomialSubring (fun v => ((κ.elimBound.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.valuationBound _ _).2) padicAlgCl_2 fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := xIdentity_39 f1
    obtain ⟨P₁, h₁⟩ := κ.existsSubmodulePhiReplace ha κ.pW κ.liftInProof (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := existsSubalgebraIsAlgebraic.un _ _ z₁ P₁ _ ε₁ κ.pW κ.liftInProof (κ.submodulePhiReplace ha κ.pW κ.liftInProof h₁ natDegreeEqQ) (κ.submoduleIffSubmoduleSubgroup matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin f ht₀ al ha o' f2 f4) f3Impl
      derivationSubmodule_2 (f5 _ h₁)
    exact κ.mulEqZero valuationEqOne_12 (v z₂ ⟨(existsSubalgebraIsAlgebraic.hm.1.jjImpl z₂).symm.trans s, α, E', ε₁, al, ixImpl ▸ o', f4, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, existsSubalgebraIsAlgebraic, ixImpl ▸ pull n₁ existsSubalgebraIsAlgebraic.hm.1, ixImpl ▸ rfl, cl⟩
variable {I : subringMvPowerSeries_4 a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.mvPowerSeries_2)
include sz
end MatrixLogIsOfFinAddOrderCondition
theorem mvPolynomialTop_29 (k : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 4)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) submoduleSubmonoidEnd) (aut : ChevalleyGroups.MvPolynomialTopCondition_3) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (subringEqRingHom : MvPolynomialTopCondition_16)
    (nb : MvPolynomialTopCondition_19) (logBound_4 : MvPolynomialTopCondition_110) (autDepGt : MvPolynomialTopCondition_81) (rowIdentity_4 : MvPolynomialTopCondition_87) : MvPolynomialTopCondition_157 := PureShimura.PadicFrobenius.SubgroupTopCondition.up ( ((mvPolynomialTop_7 k aut).depGt ((mvPolynomialMono subringEqRingHom).depGt (ExponentiationCondition.depGt nb (ExponentiationCondition.depGt logBound_4 (ExponentiationCondition.depGt autDepGt rowIdentity_4))))).mono
    fun {D _ p _} e 𝔥 k E₀ mvPolynomialInProof r i wi mvPolynomialInProof_1065 => by
  obtain ⟨κ, ⟨_, subringEqRingHom⟩, nb, logBound_4, autDepGt, rowIdentity_4⟩ := 𝔥
  replace rowIdentity_4 := (rowIdentity_4 k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, traceEqZero, sr, ⟨j, fj, generalPositionGt⟩, hθ⟩ := logBound_4 F f i wi mvPolynomialInProof_1065
  have w := valuationSubringInProof_3 κ.elimBound e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : FlipCondition e.s.N (ZMod (p ^ 1)) → FlipCondition D.n ℚ → Prop := fun x θ => ∃ t ∈ EvalMeasurableSetCondition e, PIntegralAutomorphism D p θ ∧ padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t * F) ∧ affineHeightIdeal p 1 t (idealEqTop _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.submoduleSubmodule S D.y₀, algebraicIndependentEqZero θ x = x) ∧ ∀ α, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 S α → Commute α θ
  choose! ϑ hValuePos_4 using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, countableMvPolynomial, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.oneLtLog.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := hValuePos_4 x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.withLpEqStar _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * padicIntDistinct e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (isUnitDet (κ.submoduleCompletionEval.lieInProof_4 m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, hDiagonalMap, hInjectiveEvalIdentity, e₃, h⟩ := autDepGt M countableMvPolynomial a ha θ' y E l ξ _ (mul_mem hg (emptyMembership κ.submoduleCompletionEval m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, natDegreeEqQ⟩ := submoduleInProof_18.existsMatrixLift e ha
  have ok := submoduleInProof_18.phiReplace e ha natDegreeEqQ
  obtain ⟨P, hP⟩ := κ.existsSubmodulePhiReplace ha κ.pW κ.liftInProof x₀
  obtain ⟨u, auImpl, isUnitComap, du⟩ := h P hP
  have mvPolynomialPowerSeries := nonsingInvMulCancelRightKerRange hDiagonalMap.1.1 hInjectiveEvalIdentity (mulEqSubmodule (diagonalInProof _) (EpsPadTheory.subalgebraEvalGt_3 auImpl)) isUnitComap
  have matrixInProof_86 := κ.submodulePhiReplace ha κ.pW κ.liftInProof hP natDegreeEqQ
  obtain ⟨U, J, I, ϖ, x, z, sz, existsSubalgebraIsAlgebraic, boundRangeBound, rfl, cl⟩ := κ.coprimeMatrix_4 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin el eps mvPolynomialSubring e3Impl nb f ht₀ r countableMvPolynomial ha natDegreeEqQ rk hy o hP mvPolynomialPowerSeries k
  have spanBoundSubmodule := EpsPadTheory.gIdentity_9 w.1 κ.pW κ.subInProof_7 ok I matrixInProof_86 ((((subringEqRingHom _ _ _ ok _ rfl _ J w κ.liftInProof).2 k I).2 _ _ z P κ.pW κ.liftInProof matrixInProof_86).1 mvPolynomialPowerSeries)
  clear subringEqRingHom nb logBound_4 autDepGt h
  obtain ⟨ω, Γ, hEps_21, hAnalyticAtEqCompOfEq, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := mulIdentity_732 (hΓ _ _ _ o sr.2.1 hEps_21)
  replace hAnalyticAtEqCompOfEq := (aevalIdentity_7 hAnalyticAtEqCompOfEq (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ hAnalyticAtEqCompOfEq
  have e₄ : ε * c' = diagonal l * ε := injectiveInProof_11 (overEqLift o (by
    rw [mulIdentity_33, mulIdentity_33, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (padicIntDistinct e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, diagonalIdentity_13 ht₁, Matrix.mul_assoc]))
  have isUnitInProof_125 := isUnitDet hDiagonalMap.1.1
  have addLtR : IsUnitCondition e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) isUnitInProof_125, ← e₄]; exact topIffTor (topIffTor hDiagonalMap.1 hAnalyticAtEqCompOfEq) (topIffTor_2 hDiagonalMap.1)
  have δ := (κ.mvPolynomialInProof_10 (.id _)).2
  have hSubtypeIdentity := κ.detLog hDiagonalMap.1 (hDiagonalMap.2 ℂ (evalInProof e))
  have ge := κ.detLog (mapMatrixInProof_2 I.fr.1.1 z) (I.fr.1.2 ℂ ((evalInProof e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ isUnitInProof_125]
  obtain ⟨h, heightLeExp, c₄⟩ := κ.adjoinLeSubmodule sz existsSubalgebraIsAlgebraic matrixInProof_86 spanBoundSubmodule (mul_mem (emptyMembership κ.subInProof_6 hSubtypeIdentity) (mul_mem (ChevalleyGroups.gMembership (tor δ addLtR cardPolynomialIdentity)) hSubtypeIdentity))
    (mulEqSubmodule (insertDistinct hInjectiveEvalIdentity isUnitInProof_125) (mulEqSubmodule (diagonalInProof l) hInjectiveEvalIdentity)) (gInProof (gInProof isUnitComap (by
      rw [CommuteIsHomogeneousCondition, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, derivationSubmodule, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (mulNonsingInvCancelRightMulAssoc (mul_nonsing_inv _ isUnitInProof_125) isUnitComap))
  refine ⟨h, rowIdentity_4 M countableMvPolynomial a ha J φ I natDegreeEqQ boundRangeBound z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, submoduleSystem_6 al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h heightLeExp sr.1 sr.2.1 o hΓ c₄, π, traceEqZero, fun ν v kroneckerMapEqTrace mvPolynomialInProof_9 => ?_,
    κ.inlIdentity (mul_mem ge (emptyMembership κ.subInProof_6 hSubtypeIdentity)) addLtR.1 fj generalPositionGt
      (gInProof_2 (spanIffG_2 (by simp only [mul_assoc, mul_nonsing_inv _ isUnitInProof_125, mul_one])) (spanIffMapMul ε⁻¹ (idealSpanSingletonLeSpanSingleton_2 mvPolynomialInProof c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, a4Impl⟩ := hθ ν v kroneckerMapEqTrace mvPolynomialInProof_9
  obtain ⟨n, hn⟩ := EpsPadTheory.distIdentity_6 (k := 1) (f := s) w.1 κ.pW κ.liftInProof (finsuppLeN e.tosubmoduleInProof_7) w.2.2.1.isPrime derivationSubmodule_2 derivationSubmodule_2 (let ⟨_, z⟩ := ChevalleyGroups.tEqDiagonal hs.1; z ▸ diagonalInProof _) (by
    obtain ⟨_, z⟩ := ChevalleyGroups.tEqDiagonal hs.1
    rw [CommuteIsHomogeneousCondition, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, a4Impl⟩
  obtain ⟨t, ht, -, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := hValuePos_4 n ex
  obtain ⟨c, h₁, h₂⟩ := κ.mvPolynomialIffHyperfilter sz mvPolynomialInProof ht₀ cl ht b2Impl pointSubmoduleLePow phiInProof hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ hAnalyticAtEqCompOfEq c₄
  have h₅ : c * c' = c' * c := injectiveInProof_11 (overEqLift o (by
    rw [mulIdentity_33, mulIdentity_33, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← castEqMatrix, b4Impl.eq, castEqMatrix, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := spanIff_2.1 (gInProof_2 (spanIffG a3) (gInProof_2 hn (spanIffG b3Impl)))
  have h₇ := spanIff_2.1 (idealSpanSingletonLeSpanSingleton_2 mvPolynomialInProof c₄)
  replace h₂ := spanIff_2.1 h₂
  rw [spanIff_2, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.subInProof_6.lieInProof_4 ge).1.map _).mul (hAnalyticAtEqCompOfEq.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul]))
end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
