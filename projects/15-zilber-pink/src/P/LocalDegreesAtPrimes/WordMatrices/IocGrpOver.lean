module

public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.GaussianModels.StepRankIntegrals.LubDir
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {A B n : T.Sub Unit}

theorem relDistinct_21 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  LatticeSystem.relDistinct (N := T.toLatticeSystem) ⟨A, hA⟩ ⟨B, hB⟩

theorem aEqB_25 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hvImpl : T.toLatticeSystem.logIndex B ≤ T.toLatticeSystem.logIndex A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := relEqIntegralIdentity hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (relDistinct_21 hB hA)

theorem aLeB_3 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem relIdentity_78 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.scale (-ε) n) n).toReal = ε := by
  have hC := T.L_le_C _ hn
  have le : n ≤ T.scale (-ε) n := (sIdentity hC).ge.trans (subAddCancelSubNonnegLe (by linarith) hC)
  rw [relEqIntegralIdentity (hSTendstoMem _ hn) hn le, integralIdentityIdentity_6 _ hn]
  simp

theorem aLeN (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.scale (-ε) n) n ≠ ∞ := fun ε =>
    relDistinct_21 (hSTendstoMem _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale (-ε) n) n := fun ε hε => by
    simpa only [T.rel_eq_zero_of_le (h ε hε), zero_add] using T.relBound_2 A (T.scale (-ε) n) n
  refine aLeB_3 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← relIdentity_78 hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem BoundedDegreeImpl.finrankEqSubmodule {φ : ℝ} (h : T.BoundedDegreeImpl n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.BoundedDegreeImpl (T.scale t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := lubMem
  exact ⟨(subAddCancelSubNonnegLe (by linarith [le_abs_self t]) ho).trans
      ((singleEqMul t φ ho).trans_le ((monotoneInProof t (T.scale_mem_C _ _ ho) hn).2 h.1)),
    ((monotoneInProof t hn (T.scale_mem_C _ _ ho)).2 h.2).trans
      ((singleEqMul t (-φ) ho).symm.trans_le (subAddCancelSubNonnegLe (by linarith [neg_abs_le t]) ho))⟩

end ClosedSubmoduleSystem

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {y : L2Filtration 𝔏} {R φ δ : ℝ}

theorem grpOverBound_3 (hy : y.LowStepFtopData R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale (-β) (v.realize (y.step β)) ≤ n) : (v.realizeFiltration y).pt.1 ≤ n := by
  refine ClosedSubmoduleSystem.aLeB_3 (ClosedSubmoduleSystem.relDistinct_21 (v.realizeFiltration y).pt.2 hn) fun δ hδ => ?_
  set z := y.discretize δ 0 hδ
  have hz : (v.realizeFiltration z).pt.1 ≤ n := (v.isLUB_realizeFiltration z (hy.rangeInlBound_2 hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((ClosedSubmoduleSystem.monotoneInProof _ (v.pure _).1 (v.pure _).1).2 (v.realize.mono (L2Filtration.stepBoundInProof_7 y hδ β))).trans
        (h β)
  have triImpl : v.T.rel (v.realizeFiltration y).pt.1 n ≤ v.T.rel (v.realizeFiltration y).pt.1 (v.realizeFiltration z).pt.1 := by
    simpa only [v.T.rel_eq_zero_of_le hz, add_zero] using v.T.relBound_2 _ (v.realizeFiltration z).pt.1 n
  refine (ENNReal.toReal_mono (ClosedSubmoduleSystem.relDistinct_21 (v.realizeFiltration y).pt.2 (v.realizeFiltration z).pt.2) triImpl).trans
    <| (ClosedSubmoduleSystem.relLeDist_2 _ _).trans <| (v.lipschitzWithInProof_5.dist_le_mul y z).trans ?_
  simpa [v.totalRank_eq_one] using L2Filtration.distLeMul (θ := 0) hδ y

theorem distSubSelf (y y' : L2Filtration 𝔏) {n} (h0 : v.integralIdentity n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n L2Point.o := by
  have key := (v.integralIdentityIdentity y y').2.2.2.2 n L2Point.o h0 v.integralIdentityEqZero
  simp only [v.valueEqZero_16, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact L2Filtration.distBound_103 v.totalRank_eq_one y y'

theorem distH0 (y : L2Filtration 𝔏) {n n'} (h0 : v.integralIdentity n = 0) (h0Impl : v.integralIdentity n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radius y * dist n n' := by
  have boundedDegreeMvPolynomial_7 : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.natAbsEqMul 0 0 0 m
  have key := (v.integralIdentityIdentity y 0).2.2.2.2 n n' h0 h0Impl
  simp only [boundedDegreeMvPolynomial_7, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact L2Filtration.distBound_103 v.totalRank_eq_one y 0

theorem grpOverEqZero_3 (n : v.T.toLatticeSystem.X) : v.T.limUnderAtTop_2 (v.realize ⊥) n.pt.1 = 0 := by
  rw [v.subEqBot]
  exact ClosedSubmoduleSystem.subEqZero_2 n.pt.2

theorem grpOverEqZero_4 {n : v.T.toLatticeSystem.X} (h0 : v.integralIdentity n = 0) :
    v.T.limUnderAtTop_2 (v.realize ⊤) n.pt.1 = 0 := by
  have e := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at e
  rw [v.subIdentity_2, e, show v.T.toLatticeSystem.logIndex n.pt.1 = 0 from h0, mul_zero]

theorem grpOverClosed {n : v.T.toLatticeSystem.X} (hb : v.T.BoundedDegreeImpl n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.limUnderAtTop_2 (v.realize S') n.pt.1 - v.T.limUnderAtTop_2 (v.realize S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.rank_realize] using
    ClosedSubmoduleSystem.subLeMul_2 (v.pure S) (v.pure S') (v.realize.mono h) n.pt.2 hb

theorem iocGrpOver (hy : y.LowStepFtopData R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toLatticeSystem.X}
    (h0 : v.integralIdentity n = 0) (hb : v.T.BoundedDegreeImpl n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTop_2 (v.realize (C i)) n.pt.1| ≤
      δ * (2 * dist n L2Point.o + φ) := by
  set z := y.discretize δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limUnderAtTop_2 (v.realize (y.step (i * δ))) n.pt.1 := by
    rw [v.grpOverIdentity_2 z (hy.rangeInlBound_2 hδ) n h0]
    exact hy.inlBoundEqIoc hδ (fun S => v.T.limUnderAtTop_2 (v.realize S) n.pt.1) (v.grpOverEqZero_3 n)
      (v.grpOverEqZero_4 h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n L2Point.o :=
    (v.distSubSelf y z h0).trans (by
    gcongr; simpa [v.totalRank_eq_one] using L2Filtration.distLeMul (θ := 0) hδ y)
  have rangeEqSub := iocEqAdd (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at rangeEqSub
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [CompleteRankLattice.leTopOrdNonnegLe a, CompleteRankLattice.padicValRatNonneg b, v.totalRank_eq_one]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.limUnderAtTop_2 (v.realize (y.step (i * δ))) n.pt.1 - v.T.limUnderAtTop_2 (v.realize (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.grpOverClosed hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (RealValuedLattice.strictMonotoneLe (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, rangeEqSub]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end GeometryPlace

end ArithmeticProofFramework
