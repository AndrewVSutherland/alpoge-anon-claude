module

public import P.GaloisGaussianGeometry.PlaceApproximationBounds.DistBound
public import P.RationalPointApproximation.StepIntegrals.RelationGt

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

def integralIdentity_19 : Set B.T.toLatticeSystem.X := {m | B.surjectiveIffValuation.integralIdentity m = 0}

def integralIdentity_15 : Set B.T.toLatticeSystem.X := {n | B.surjectiveIffValuation.integralIdentity n = 0 ∧ ElimInrCondition B.T n.pt.1}

variable {B}

namespace ConcaveOnConvexIciTheory

theorem integralIdentityEqZero_6 {n : B.T.toLatticeSystem.X} (h : ElimInrCondition B.T n.pt.1) (hn : B.surjectiveIffValuation.integralIdentity n = 0)
    {m : B.T.toLatticeSystem.X} (hm : B.surjectiveIffValuation.integralIdentity m = 0) :
    (B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.integralIdentity ((algebraicIndependentEqZero h).symm m) = 0 := by
  have h1 := ClosedImpl.integralIdentityIdentity_12 h ((algebraicIndependentEqZero h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toLatticeSystem.logIndex ((algebraicIndependentEqZero h).symm m).pt.1 = B.T.toLatticeSystem.logIndex m.pt.1 :=
    congrArg B.T.toLatticeSystem.logIndex (subtypeEqInProof_3 h m)
  have h3 : B.T.toLatticeSystem.logIndex m.pt.1 = 0 := hm
  have h4 : B.T.toLatticeSystem.logIndex n.pt.1 = 0 := hn
  show (B.T.isTranscendenceBasisInProof n.pt.1 h).toLatticeSystem.logIndex ((algebraicIndependentEqZero h).symm m).pt.1 = 0
  linarith

theorem subtypeEqInProof_4 {n : B.T.toLatticeSystem.X} (h : ElimInrCondition B.T n.pt.1) : algebraicIndependentEqZero h L2Point.o = n :=
  L2Point.ext (Subtype.ext (subtypeEqClosedEq h))

theorem zIdentity_64 {z : M.F} (hz : CardFilterCondition z) : z.shiftByNegFirstMoment = z := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [show z.firstMoment = 0 from hz, neg_zero, L2Filtration.natAbsEqX]

theorem pIdentity_70 {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    IsCompleteCAT0.geodesicPoint x y t = p := by
  have hc := IsCompleteCAT0.dist_sq_geodesicPoint_le x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (IsCompleteCAT0.geodesicPoint x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem distIdentity_162 {n : B.T.toLatticeSystem.X} (h : ElimInrCondition B.T n.pt.1) (x : (B.T.isTranscendenceBasisInProof n.pt.1 h).toLatticeSystem.X) :
    dist (algebraicIndependentEqZero h x) n = dist x L2Point.o := by
  have l := (algebraicIndependentEqZero h).dist_eq x L2Point.o
  rwa [subtypeEqInProof_4 h] at l

end ConcaveOnConvexIciTheory

theorem aevalIffEqBot_2 {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) : mvPolynomialEqLam B n 0 = n := by
  rw [unfoldDifPosEq hn.2, GeometryPlace.integralIdentityEq]
  exact ConcaveOnConvexIciTheory.subtypeEqInProof_4 hn.2

theorem distBound_211 {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) {z z' : M.F} (hz : CardFilterCondition z)
    (hz' : CardFilterCondition z') : dist (mvPolynomialEqLam B n z) (mvPolynomialEqLam B n z') ≤ dist z z' := by
  rw [unfoldDifPosEq hn.2, unfoldDifPosEq hn.2]
  refine ((algebraicIndependentEqZero hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.integralIdentityIdentity z z').1
  rw [ConcaveOnConvexIciTheory.zIdentity_64 hz, ConcaveOnConvexIciTheory.zIdentity_64 hz'] at l
  exact l

theorem distIdentity_131 {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) {z : M.F} (hz : CardFilterCondition z) :
    dist (mvPolynomialEqLam B n z) n = radius z := by
  rw [unfoldDifPosEq hn.2]
  exact (ConcaveOnConvexIciTheory.distIdentity_162 hn.2 _).trans
    (((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.distIdentity_5 z).trans (by rw [ConcaveOnConvexIciTheory.zIdentity_64 hz]))

theorem powBoundInProof_235 {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) {y z : M.F} (hy : CardFilterCondition y)
    (hz : CardFilterCondition z) : B.surjectiveIffValuation.b y n + conePairing y z ≤ B.surjectiveIffValuation.b y (mvPolynomialEqLam B n z) := by
  have hm : B.surjectiveIffValuation.integralIdentity (mvPolynomialEqLam B n z) = 0 := (integralIdentityIdentity_25 hn.2 z).trans hn.1
  have e1 := subIdentity_89 hn.2 hn.1 y hm
  have e3Impl : (algebraicIndependentEqZero hn.2).symm (mvPolynomialEqLam B n z) = (B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.isUnitIffEval z := by
    rw [unfoldDifPosEq hn.2]
    exact (algebraicIndependentEqZero hn.2).symm_apply_apply _
  rw [e3Impl] at e1
  have e2 := ((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.matrixEqDist y z).1
  rw [ConcaveOnConvexIciTheory.zIdentity_64 hy, ConcaveOnConvexIciTheory.zIdentity_64 hz] at e2
  linarith

theorem distBound_306 {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) {m : B.T.toLatticeSystem.X}
    (hm : m ∈ integralIdentity_19 B) {y : M.F} (hy : CardFilterCondition y) :
    dist m (mvPolynomialEqLam B n y) ^ 2 ≤ dist m n ^ 2 + radius y ^ 2 - 2 * (B.surjectiveIffValuation.b y m - B.surjectiveIffValuation.b y n) := by
  have hm0 : B.surjectiveIffValuation.integralIdentity m = 0 := hm
  have hm' := ConcaveOnConvexIciTheory.integralIdentityEqZero_6 hn.2 hn.1 hm0
  have e1 := subIdentity_89 hn.2 hn.1 y hm0
  have e2 := ((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.matrixEqDist y y).2 _ hm'
  rw [ConcaveOnConvexIciTheory.zIdentity_64 hy, e1] at e2
  have d1 : dist m (mvPolynomialEqLam B n y) = dist ((algebraicIndependentEqZero hn.2).symm m) ((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.isUnitIffEval y) := by
    rw [unfoldDifPosEq hn.2]
    calc dist m (algebraicIndependentEqZero hn.2 ((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.isUnitIffEval y))
        = dist (algebraicIndependentEqZero hn.2 ((algebraicIndependentEqZero hn.2).symm m)) (algebraicIndependentEqZero hn.2 ((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.isUnitIffEval y)) := by
          rw [(algebraicIndependentEqZero hn.2).apply_symm_apply]
      _ = _ := (algebraicIndependentEqZero hn.2).dist_eq _ _
  have d2 : dist m n = dist ((algebraicIndependentEqZero hn.2).symm m) L2Point.o := by
    have l := ConcaveOnConvexIciTheory.distIdentity_162 hn.2 ((algebraicIndependentEqZero hn.2).symm m)
    rwa [(algebraicIndependentEqZero hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem distHm {m m' : B.T.toLatticeSystem.X} (hm : m ∈ integralIdentity_19 B) (hm' : m' ∈ integralIdentity_19 B)
    {y y' : M.F} (hy : CardFilterCondition y) (hy' : CardFilterCondition y') :
    |(B.surjectiveIffValuation.b y m - B.surjectiveIffValuation.b y' m) - (B.surjectiveIffValuation.b y m' - B.surjectiveIffValuation.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.surjectiveIffValuation.integralIdentityIdentity y y').2.2.2.2 m m' hm hm'
  rwa [ConcaveOnConvexIciTheory.zIdentity_64 hy, ConcaveOnConvexIciTheory.zIdentity_64 hy'] at l

theorem valueEqZero_221 {m : B.T.toLatticeSystem.X} (hm : m ∈ integralIdentity_19 B) : B.surjectiveIffValuation.b 0 m = 0 := by
  have l := B.surjectiveIffValuation.natAbsEqMul 0 0 0 m
  rw [L2Filtration.natAbsEqX, RadialMetricAction.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem mulIdentity_529 {m : B.T.toLatticeSystem.X} (hm : m ∈ integralIdentity_19 B) (ξ : ℝ≥0) {y : M.F}
    (hy : CardFilterCondition y) : B.surjectiveIffValuation.b (ξ • y) m = ξ * B.surjectiveIffValuation.b y m := by
  have l := B.surjectiveIffValuation.natAbsEqMul ξ 0 y m
  rwa [L2Filtration.natAbsEqX] at l

theorem concaveOnGtToNNReal {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) {y z : M.F} (hy : CardFilterCondition y)
    (hz : CardFilterCondition z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.surjectiveIffValuation.b y (mvPolynomialEqLam B n (s.toNNReal • z)) := by
  have logInProof_154 : IsCompleteCAT0.DistLimUnderCondition (fun ξ : ℝ≥0 => mvPolynomialEqLam B n (ξ • z)) (radius z.shiftByNegFirstMoment) := by
    intro s t
    show dist (mvPolynomialEqLam B n (s • z)) (mvPolynomialEqLam B n (t • z)) = _
    rw [unfoldDifPosEq hn.2, unfoldDifPosEq hn.2]
    exact ((algebraicIndependentEqZero hn.2).dist_eq _ _).trans (((B.isTranscendenceBasisInProof n.pt.1 hn.2).surjectiveIffValuation.integralIdentityIdentity z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have hs0Impl : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hptImpl : mvPolynomialEqLam B n (((1 - b) • s + b • s').toNNReal • z) =
      IsCompleteCAT0.geodesicPoint (mvPolynomialEqLam B n (s.toNNReal • z)) (mvPolynomialEqLam B n (s'.toNNReal • z)) b := by
    symm
    apply ConcaveOnConvexIciTheory.pIdentity_70 hb1
    · have r1 := logInProof_154 (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := logInProof_154 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hs0Impl,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := logInProof_154 (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := logInProof_154 s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hs0Impl,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.surjectiveIffValuation.b y (mvPolynomialEqLam B n (s.toNNReal • z)) + b • B.surjectiveIffValuation.b y (mvPolynomialEqLam B n (s'.toNNReal • z)) ≤
    B.surjectiveIffValuation.b y (mvPolynomialEqLam B n (((1 - b) • s + b • s').toNNReal • z))
  rw [hptImpl, smul_eq_mul, smul_eq_mul]
  exact B.surjectiveIffValuation.distSubZero y _ _ b hb1

variable (B)

def PairCondition.subInProof_54 : MetricSpaceStepConditionConcaveOn (M.Sub Unit) B.T.toLatticeSystem.X where
  Z := integralIdentity_19 B
  BsImpl := integralIdentity_15 B
  R := mvPolynomialEqLam B
  b := B.surjectiveIffValuation.b
  hZInclusion := fun _ hn => hn.1
  hZMembership := fun n hn z _ => by
    show B.surjectiveIffValuation.integralIdentity (mvPolynomialEqLam B n z) = 0
    rw [integralIdentityIdentity_25 hn.2]
    exact hn.1
  stepCondition_10 := fun n hn z _ a ha => ⟨by
    show B.surjectiveIffValuation.integralIdentity (mvPolynomialEqLam B n z) = 0
    rw [integralIdentityIdentity_25 hn.2]
    exact hn.1, divLeOneCastNonneg hn.2 ha⟩
  matrixEqZero_22 := fun _ hn => aevalIffEqBot_2 hn
  hDistBound_6 := fun _ hn _ _ hz hz' => distBound_211 hn hz hz'
  hDistBound_7 := fun _ hn _ hn' z _ => distBound_214 hn.2 hn'.2 hn.1 hn'.1 z
  hDistIdentity_4 := fun _ hn _ hz => distIdentity_131 hn hz
  hMatrixBound_7 := fun _ hn _ _ hy hz => powBoundInProof_235 hn hy hz
  cmp := fun _ hn _ hm _ hy => distBound_306 hn hm hy
  subLeDist_3 := fun _ hm _ hm' _ _ hy hy' => distHm hm hm' hy hy'
  boundedDegreeMvPolynomial_7 := fun _ hm => valueEqZero_221 hm
  natAbsEqMul := fun _ hm ξ _ hy => mulIdentity_529 hm ξ hy
  parInProof_4 := fun _ hn _ _ hy hz => concaveOnGtToNNReal hn hy hz

end ArtinLSeries.PlaceApproximation
