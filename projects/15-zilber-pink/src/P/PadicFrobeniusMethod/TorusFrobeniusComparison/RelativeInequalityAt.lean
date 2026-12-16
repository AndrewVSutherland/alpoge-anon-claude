import P.PadicFrobeniusMethod.TorusFrobeniusComparison.EpsEqOnSetClosure
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Module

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
theorem idealSpanSingletonLeSpanSingleton_2 {n k : ℕ} {A : Type} [CommRing A] {g h : FlipCondition n A} (mvPolynomialInProof : 0 < k) (c : affineHeightIdeal p k g h) : affineHeightIdeal p 1 g h :=
  fun i j => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ mvPolynomialInProof) (c i j)
theorem swap {N : Type} [Monoid N] {h t s c c' : N} (u : IsUnit (s * c')) (a : h * s * c' = s) (b : s * c = t * s) (d : c * c' = c' * c) :
    h * t = t * h := u.mul_right_cancel (by
  rw [mul_assoc t, ← mul_assoc h, a, mul_assoc, ← mul_assoc t, ← b, mul_assoc, d, ← mul_assoc, ← mul_assoc, a])
theorem injectiveInProof_11 {g h : submoduleSystemCoprime e} (u : padicIntDistinct e g = padicIntDistinct e h) : g = h := Matrix.map_injective injectiveEval u
theorem diagonalIdentity_13 {t} (h : t ∈ T e.H ⊤) (d) : t * padicIntDistinct e (diagonal d : submoduleSystemCoprime e) = padicIntDistinct e (diagonal d) * t := by
  obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal h
  rw [show padicIntDistinct e (diagonal d) = _ from diagonal_map (map_zero (evalInProof e)), commute_diagonal]
theorem mulIdentity_732 {R : Type} [CommRing R] {x : R →+* e.W} {g : FlipCondition e.s.N R} {E E' : subringInProof_4 e} (h : E' = (g.map (e.ι.comp x)).map e.w.V.subtype * E) :
    E' = padicIntDistinct e (g.map x) * E := h.trans (congrArg (· * E) (Matrix.ext fun _ _ => rfl))
theorem MatrixLogIsOfFinAddOrderCondition.withLpEqStar (κ : MatrixLogIsOfFinAddOrderCondition e) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) {F t S α L} {a : MvPolynomialTotalDegreeCondition e L} {ξ y E} {ε : submoduleSystemCoprime e} (f : Et e F) (ht : t ∈ T e.H ⊤)
    (al : matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.subringInProof_3 ξ y E) (b : IsUnitCondition e.H.L ε) (u : padicIntDistinct e ε * E * idealEqFinrank α = t * padicIntDistinct e F) : SubalgebraSubringCondition e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.mulIdentity_482 topEquivFin e (B.submoduleIff_12.1 (B.aMemSubmonoid κ.submoduleSubgroup matrixMvPolynomial arithmeticActionIdentity_3 (matrixMemSubgroupZMod h) (q := ⟨⟨3, Nat.prime_three⟩, κ.submoduleSubgroup.ne⟩) (j := 1)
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

def RelativeInequalityAt {X : Prop} {S : MulIdentityMvPolynomialCondition} (_ : X = subringInProof_10 S) (e : padicAlgCl D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : MvPolynomialTotalDegreeCondition e (3 * M)} {φ : a.R →+* a.R} {U J : supportSup e} {S : CoeffConstantZeroCondition D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : FlipCondition e.s.N ℂ}
  {y : MatrixMvPolynomialCondition D.n ℝ} {E : subringInProof_4 e} {P : submoduleSystemCoprime e}
def submoduleDep_5 (I : subringMvPowerSeries_4 a J φ k) (S : CoeffConstantZeroCondition D.n) (E₀ : subringInProof_4 e) : Set (J.S →+* e.W) := {z | z ∈ J.mvPowerSeries_2 ∧ ∃ α E ε, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 S α ∧
  a.subringInProof_3 ((e.ι.comp z).comp I.x) (algebraicIndependentEqZero α D.y₀) E ∧ padicIntDistinct e ε * E * idealEqFinrank α = E₀ ∧ affineHeightIdeal p k (I.e.map z) ε}
namespace MatrixLogIsOfFinAddOrderCondition
variable (κ : MatrixLogIsOfFinAddOrderCondition e)
include κ
theorem subInProof_7 : p ≠ 2 := by have := κ.submoduleSubgroup; omega
theorem valuationIdentity_6 (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (nb : RelativeInequalityAt (rfl : mulIdentityEqMatrix = subringInProof_10 _) e) (f : Et e F)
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
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := existsSubalgebraIsAlgebraic.un _ _ z₁ P₁ _ ε₁ κ.pW κ.liftInProof (κ.submodulePhiReplace ha κ.pW κ.liftInProof h₁ natDegreeEqQ) (κ.withLpEqStar matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin f ht₀ al ha o' f2 f4) f3Impl
      derivationSubmodule_2 (f5 _ h₁)
    exact κ.mulEqZero valuationEqOne_12 (v z₂ ⟨(existsSubalgebraIsAlgebraic.hm.1.jjImpl z₂).symm.trans s, α, E', ε₁, al, ixImpl ▸ o', f4, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, existsSubalgebraIsAlgebraic, ixImpl ▸ pull n₁ existsSubalgebraIsAlgebraic.hm.1, ixImpl ▸ rfl, cl⟩
variable {I : subringMvPowerSeries_4 a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.mvPowerSeries_2)
include sz
theorem adjoinLeSubmodule {ϖ : U.S →+* J.S} {x} (existsSubalgebraIsAlgebraic : InjectiveRangeCondition_2 I ϖ x) (b : repEqZero p e.H (e.subMemSubmodule a φ) e.toRingHomSubtype (z.comp I.x) P) (spanBoundSubmodule : CommuteIsHomogeneousCondition e.toRingHomSubtype P (I.c.G.map z) (I.e.map z))
    {c} (m : c ∈ G e.H ⊤ ⊤) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ c) (cc : CommuteIsHomogeneousCondition e.toRingHomSubtype P P c) : ∃ h ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, affineHeightIdeal p k (h * I.e.map z * c) (I.e.map z) := by
  have u := isUnitDet (κ.subInProof_6.lieInProof_4 m).1
  rw [existsSubalgebraIsAlgebraic.hm.2.1] at b
  obtain ⟨z₂, ⟨e₅, c₂⟩, -⟩ := existsSubalgebraIsAlgebraic.un _ _ (z.comp ϖ) P _ _ κ.pW κ.liftInProof b (κ.matrixFull (mul_mem (κ.detLog (mapMatrixInProof_2 I.fr.1.1 z) (I.fr.1.2 ℂ ((evalInProof e).comp z)))
    (emptyMembership κ.subInProof_6 m))) (mulEqSubmodule (kerRange I.fr.2.1 z) (insertDistinct f u)) (aevalIdentitySumIdentityMap z I.ok.2.2) (gInProof (mulNonsingInvCancelRightMulAssoc (mul_nonsing_inv _ u) cc) spanBoundSubmodule)
  obtain ⟨h, heightLeExp, c₃⟩ := existsSubalgebraIsAlgebraic.tr _ z z₂ κ.pW κ.valuationBound.isPrime e₅.symm
  rw [show z.comp J.j = _ from sz] at c₃
  exact ⟨h, heightLeExp, gInProof_2 (spanIffMapMul _ (gInProof_2 (spanIffG c₃) c₂)) (spanIffG_2 (nonsing_inv_mul_cancel_right _ _ u))⟩
theorem mvPolynomialIffHyperfilter (mvPolynomialInProof : 0 < k) (ht₀ : t₀ ∈ T e.H ⊤) (cl : ∀ b, (∀ z ∈ submoduleDep_5 I S (t₀ * padicIntDistinct e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b) {t θ} (ht : t ∈ EvalMeasurableSetCondition e)
    (b2Impl : padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t * F)) (pointSubmoduleLePow : ∀ x ∈ D.submoduleSubmodule S D.y₀, algebraicIndependentEqZero θ x = x) (phiInProof : ∀ α, matrixInProof_3.StepSubmoduleSystemCondition D e.r 3 S α → Commute α θ)
    (hy : y ∈ D.submoduleSubmodule S D.y₀) (o : a.subringInProof_3 (e.ι.comp (z.comp I.x)) y E) (q : SubgroupSubgroupOfCarrier a (e.ι.comp (z.comp I.x)) θ) :
    ∃ c, E * idealEqFinrank θ = padicIntDistinct e c * E ∧ affineHeightIdeal p 1 (I.e.map z * c) (t * I.e.map z) := by
  obtain ⟨ω, Γ, hEps_21, -, q⟩ := q
  have w := valuationSubringInProof_3 κ.elimBound e.toLoc
  have ev : ∀ z ∈ J.mvPowerSeries_2, (I.e * Γ.map I.x - t.map J.j * I.e).map z = I.e.map z * Γ.map (z.comp I.x) - t * I.e.map z := fun z s => by
    rw [Matrix.map_sub _ (map_sub z), Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp,
      ← RingHom.coe_comp, show z.comp J.j = _ from s, RingHom.coe_id, Matrix.map_id]
  have h₂ : affineHeightIdeal p 1 (I.e.map z * Γ.map (z.comp I.x)) (t * I.e.map z) := fun i j => by
    rw [pow_one, ← ev z sz]
    refine mem_span_singleton.2 (EpsPadTheory.degreeOfEqMinpoly w.2.2.1.isPrime ((cl (I.x ω * (I.e * Γ.map I.x - t.map J.j * I.e) i j)
      fun z' ⟨s, α, E', ε', al, o', u, c⟩ => ?_).trans (map_mul z _ _).dvd) (κ.mulEqZero hEps_21))
    rw [map_mul]
    by_cases d : (p : e.W) ∣ z' (I.x ω)
    · exact d.mul_right _
    have h₃ := mulIdentity_732 (q (e.ι.comp (z'.comp I.x)) _ _ o' (by
      rw [← mulIdentity_6, ← (phiInProof α al).eq, mulIdentity_6, pointSubmoduleLePow _ ⟨(matrixInProof_448 e).elim fun _ c => c.1, (sub_self D.y₀).symm ▸ zero_mem _⟩])
      ((isUnitInProof_3 w.2.1 w.2.2.1 d).map e.ι))
    have h₄ : ε' * Γ.map (z'.comp I.x) = t * ε' := injectiveInProof_11 (overEqLift o' (eIdentity_10 al.1.choose_spec (by
      obtain ⟨_, rfl⟩ := ChevalleyGroups.tEqDiagonal ht.1
      rw [mulIdentity_33, mulIdentity_33, Matrix.mul_assoc _ _ E', ← h₃, ← Matrix.mul_assoc, Matrix.mul_assoc _ (idealEqFinrank _), ← castEqMatrix, ← (phiInProof α al).eq, castEqMatrix,
        ← Matrix.mul_assoc, u, Matrix.mul_assoc _ _ E', Matrix.mul_assoc _ _ (idealEqFinrank α), u, Matrix.mul_assoc, b2Impl, mulIdentity_33, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, diagonalIdentity_13 ht₀])))
    have := idealSpanSingletonLeSpanSingleton_2 mvPolynomialInProof (gInProof_2 (spanIffMapMul _ c) (gInProof_2 (spanIffG_2 h₄) (spanIffMapMul_2 t (spanIffG c)))) i j
    rw [pow_one, ← ev z' s] at this
    exact (mem_span_singleton.1 this).mul_left _
  exact ⟨_, mulIdentity_732 (q _ _ _ o (pointSubmoduleLePow y hy) hEps_21), h₂⟩
omit sz in
theorem inlIdentity {h n π : submoduleSystemCoprime e} {l j} (genIdentity : n ∈ G e.H ⊤ ⊤) (addLtR : IsUnit (diagonal l)) (fj : subalgebraValuationSubring e.H π j) (generalPositionGt : IsUnit (l j ^ (2 * (p - 1)) - 1))
    (diagonalInProof_6 : affineHeightIdeal p 1 (h * n * diagonal l) n) : ∃ (x : e.W) (v : MatrixMvPolynomialCondition e.s.N e.W), IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧
      π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j := by
  obtain ⟨b, hb⟩ := ((Pi.isUnit_iff.1 (isUnit_diagonal.1 addLtR)) j).exists_left_inv
  refine ⟨b, n *ᵥ Pi.single j 1, ?_, ?_, by rw [mulVec_mulVec, (cenImpl (κ.mvPolynomialInProof_10 (.id _)).2 fj.2.1 genIdentity).eq, ← mulVec_mulVec, fj.2.2], fun a => ?_⟩
  · have := (((IsUnit.of_mul_eq_one _ hb).pow (2 * (p - 1))).mul generalPositionGt).neg
    rwa [mul_sub, ← mul_pow, hb, one_pow, mul_one, neg_sub] at this
  · obtain ⟨a, -, h⟩ := exists_of_isUnit_sum (s := Finset.univ) (f := fun a => n⁻¹ j a * n a j)
      (((congrFun₂ (nonsing_inv_mul _ (isUnitDet (κ.subInProof_6.lieInProof_4 genIdentity).1)) j j).trans (one_apply_eq j)).symm ▸ isUnit_one :)
    exact ⟨a, by simpa using isUnit_of_mul_isUnit_right h⟩
  have := (mem_span_singleton.1 (diagonalInProof_6 a j)).mul_left b
  rw [pow_one, Matrix.sub_apply, mul_diagonal, mul_sub, mul_left_comm, hb, mul_one] at this
  rw [mulVec_mulVec]
  simpa using this
end MatrixLogIsOfFinAddOrderCondition

theorem autDepGt_2 (k : subringInProof_10 submoduleSubmonoidEnd) (aut : ChevalleyGroups.SubfieldCountableCondition) (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : SubLieCondition) (topEquivFin : IntegralBoundCenCondition) (el : IdealIsAdicCompleteCondition) (eps : EtaleIsNoetherianRingCondition) (mvPolynomialSubring : ProdSymCondition) (e3Impl : IsHausdorffCondition) (subringEqRingHom : IsUnitSubringCondition)
    (nb : mulIdentityEqMatrix) (logBound_4 : logBound_19) (autDepGt : SubringSubalgebraCondition_11) (rowIdentity_4 : EvalConditionSubalgebraCondition) : MvPolynomialIsUnitCondition_2 := ((mulLeCast k aut).depGt ((laurentPolynomial subringEqRingHom).depGt (subringInProof_10.depGt nb (subringInProof_10.depGt logBound_4 (subringInProof_10.depGt autDepGt rowIdentity_4))))).mono
    fun {D _ p _} e 𝔥 k E₀ mvPolynomialInProof r i wi mvPolynomialInProof_1065 => by
  obtain ⟨κ, ⟨_, subringEqRingHom⟩, nb, logBound_4, autDepGt, rowIdentity_4⟩ := 𝔥
  replace rowIdentity_4 := (rowIdentity_4 k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, traceEqZero, sr, ⟨j, fj, generalPositionGt⟩, hθ⟩ := logBound_4 F f i wi mvPolynomialInProof_1065
  have w := valuationSubringInProof_3 κ.elimBound e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : FlipCondition e.s.N (ZMod (p ^ 1)) → FlipCondition D.n ℚ → Prop := fun x θ => ∃ t ∈ EvalMeasurableSetCondition e, SubmoduleSystem D p θ ∧ padicIntDistinct e F * idealEqFinrank θ = padicIntDistinct e (t * F) ∧ affineHeightIdeal p 1 t (idealEqTop _ x) ∧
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
  obtain ⟨U, J, I, ϖ, x, z, sz, existsSubalgebraIsAlgebraic, boundRangeBound, rfl, cl⟩ := κ.valuationIdentity_6 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin el eps mvPolynomialSubring e3Impl nb f ht₀ r countableMvPolynomial ha natDegreeEqQ rk hy o hP mvPolynomialPowerSeries k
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
  exact swap (((κ.subInProof_6.lieInProof_4 ge).1.map _).mul (hAnalyticAtEqCompOfEq.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul])

end PureShimura.PadicEtaleCharts.CommuteDiagonalDiagonalMapTheory
