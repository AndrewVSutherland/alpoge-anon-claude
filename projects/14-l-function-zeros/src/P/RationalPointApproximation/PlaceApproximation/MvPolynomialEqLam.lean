module
public import P.RationalPointApproximation.PlaceApproximation.IsoToF
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.RationalPointApproximation.PlaceApproximation.IntegrableGtGrpOver
public import P.RationalPointApproximation.PlaceApproximation.ExistsRangeStep
public import P.RationalPointApproximation.PlaceApproximation.BoundedDegree
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.MatrixLeStep

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

open Classical in
def mvPolynomialEqLam (n : B.T.toLatticeSystem.X) (z : M.F) : B.T.toLatticeSystem.X :=
  if h : ElimInrCondition B.T n.pt.1 then algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z) else n

variable {B} {n : B.T.toLatticeSystem.X}

theorem unfoldDifPosEq (h : ElimInrCondition B.T n.pt.1) (z : M.F) :
    mvPolynomialEqLam B n z = algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z) := by
  unfold mvPolynomialEqLam
  rw [dif_pos h]

theorem integralIdentityEqZero_6 (h : ElimInrCondition B.T n.pt.1) (hn : B.surjectiveIffValuation.integralIdentity n = 0) {m : B.T.toLatticeSystem.X}
    (hm : B.surjectiveIffValuation.integralIdentity m = 0) : (B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.integralIdentity ((algebraicIndependentEqZero h).symm m) = 0 := by
  have h1 := ClosedImpl.integralIdentityIdentity_12 h ((algebraicIndependentEqZero h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toLatticeSystem.logIndex ((algebraicIndependentEqZero h).symm m).pt.1 = B.T.toLatticeSystem.logIndex m.pt.1 :=
    congrArg B.T.toLatticeSystem.logIndex (subtypeEqInProof_3 h m)
  have h3 : B.T.toLatticeSystem.logIndex m.pt.1 = 0 := hm
  have h4 : B.T.toLatticeSystem.logIndex n.pt.1 = 0 := hn
  show (B.T.isTranscendenceBasisInProof n.pt.1 h).toLatticeSystem.logIndex ((algebraicIndependentEqZero h).symm m).pt.1 = 0
  linarith

theorem grpOverIdentity_31 (h : ElimInrCondition B.T n.pt.1) (S : M.Sub Unit) (m : B.T.toLatticeSystem.X) :
    (B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.T.limUnderAtTop_2 ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.realize S) ((algebraicIndependentEqZero h).symm m).pt.1 =
      B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize S) m.pt.1 - B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize S) n.pt.1 := by
  have e := valueNonnegBoundedDegree h (B.hGrpOverIdentity S).1 m.pt.2
  have e2 : ((algebraicIndependentEqZero h).symm m).pt.1 = m.pt.1 := subtypeEqInProof_3 h m
  rw [e2]
  exact e

theorem continuousGt_45 (v : GeometryPlace (M.Sub Unit)) {k : v.T.toLatticeSystem.X} (hk : v.integralIdentity k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k L2Point.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.integralIdentityIdentity y y').2.2.2.2 k L2Point.o hk v.integralIdentityEqZero
  rw [v.valueEqZero_16, v.valueEqZero_16, sub_self, sub_zero] at l
  have l2Impl := L2Filtration.distBound_103 v.totalRank_eq_one y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k L2Point.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * dist k L2Point.o := l
    _ ≤ (2 * dist y y') * dist k L2Point.o := mul_le_mul_of_nonneg_right l2Impl dist_nonneg
    _ = 2 * dist k L2Point.o * dist y y' := by ring

theorem subIdentity_89 (h : ElimInrCondition B.T n.pt.1) (hn : B.surjectiveIffValuation.integralIdentity n = 0) (y : M.F) {m : B.T.toLatticeSystem.X}
    (hm : B.surjectiveIffValuation.integralIdentity m = 0) :
    (B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.b y ((algebraicIndependentEqZero h).symm m) = B.surjectiveIffValuation.b y m - B.surjectiveIffValuation.b y n := by
  have hm' := integralIdentityEqZero_6 h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.b y ((algebraicIndependentEqZero h).symm m) = B.surjectiveIffValuation.b y m - B.surjectiveIffValuation.b y n := by
    intro y hy
    rw [GeometryPlace.grpOverIdentity_2 _ y hy _ hm', GeometryPlace.grpOverIdentity_2 _ y hy _ hm,
      GeometryPlace.grpOverIdentity_2 _ y hy _ hn, ← MeasureTheory.integral_sub
        (OrdConnectedBddBelowTheory.integrableGtGrpOver _ hy hm) (OrdConnectedBddBelowTheory.integrableGtGrpOver _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      grpOverIdentity_31 h (y.step β) m)
  have key := Continuous.ext_on L2Filtration.dense_finiteRange (continuousGt_45 _ hm')
    ((continuousGt_45 _ hm).sub (continuousGt_45 _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem tendstoGtInlBound (h : ElimInrCondition B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z))) := by
  have hENNRealGt : totalRank (M.Sub Unit) = 1 := B.surjectiveIffValuation.totalRank_eq_one
  have hc : Tendsto (fun k : ℕ => (B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.integralIdentityIdentity (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have l2Impl := L2Filtration.distBound_103 B.surjectiveIffValuation.totalRank_eq_one (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have expLeNorm := L2Filtration.distLeMul (θ := 0) (hδ k) z
      rw [hENNRealGt, Real.sqrt_one, mul_one, dist_comm] at expLeNorm
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((algebraicIndependentEqZero h).continuous.tendsto _).comp hc

theorem divLeOneCastNonneg (h : ElimInrCondition B.T n.pt.1) {z : M.F} {a : ℝ} (hz : StepCondition z a) :
    ElimInrCondition B.T (mvPolynomialEqLam B n z).pt.1 := by
  rw [unfoldDifPosEq h]
  obtain ⟨φ, hφ⟩ := PureBotLeTheory.existsRangeStep B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := LeOfRealIffToRealLeTendstoOfRealTheory.boundedDegree_64 (tendstoGtInlBound h z hδ) fun k =>
    (congrArg (fun p => B.T.BoundedDegreeImpl p φ) (subtypeEqInProof h _)).mpr
      (hφ _ (StepCondition.rangeInlBound_2 hz (hδ k))
        (StepCondition.negLeNegTransLt (StepCondition.inlBound hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z)).pt.2, φ, hb⟩

theorem integralIdentityIdentity_25 (h : ElimInrCondition B.T n.pt.1) (z : M.F) : B.surjectiveIffValuation.integralIdentity (mvPolynomialEqLam B n z) = B.surjectiveIffValuation.integralIdentity n := by
  rw [unfoldDifPosEq h]
  have h0 : (B.T.isTranscendenceBasisInProof n.pt.1 h).toLatticeSystem.logIndex ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z).pt.1 = 0 :=
    ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.integralIdentityIdentity z z).2.1
  have h1 := ClosedImpl.integralIdentityIdentity_12 h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toLatticeSystem.logIndex (algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z)).pt.1 =
      B.T.toLatticeSystem.logIndex ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z).pt.1 :=
    congrArg B.T.toLatticeSystem.logIndex (subtypeEqInProof h _)
  show B.T.toLatticeSystem.logIndex (algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof n.pt.1 h).surjectiveIffValuation.isUnitIffEval z)).pt.1 = B.T.toLatticeSystem.logIndex n.pt.1
  linarith

end ArtinLSeries.PlaceApproximation
