module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MaxLeRange
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MetricSpaceMemElimFixData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace CastRingHomSeparableCondition
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ν : A.CharZeroInjectiveCondition) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : renamingGroup MixedAlphabetIndex) : A.CharZeroInjectiveCondition :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.integralIdentityIdentity_3 ℓ g _).1.trans (ν.integralIdentity ℓ)⟩
def zMemRange (s : Finset (Fin B)) : A.CharZeroInjectiveCondition := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.integralIdentity⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) L2Point.o * Real.log ℓ

theorem logNonneg_38 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem sizeNonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (logNonneg_38 ℓ)

theorem sizeIdentity_4 (g : renamingGroup MixedAlphabetIndex) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) L2Point.o * _ = _
  conv_lhs => rw [← (A.integralIdentityIdentity_3 ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem univEqFinrankIdentity : zMemRange ν c .univ = ν := by
  cases ν
  simp [zMemRange]

theorem suppLogIdentity (g : renamingGroup MixedAlphabetIndex) (hy : A.IsFiniteStepGenerated y) : d.suppLog (move ν g) (A.toGaussianGeometry.actFiltration g y) = d.suppLog ν y := by
  simp only [ArakelovDegree.suppLog, move, d.actNatAbsEq g hy, (A.placeEq _ g y y _).2]

theorem suppLogIdentity_6 {g : renamingGroup MixedAlphabetIndex} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.IsFiniteStepGenerated y) :
    d.suppLog ν (A.toGaussianGeometry.actFiltration g y) = d.suppLog ν y := by
  simp only [ArakelovDegree.suppLog, d.actNatAbsEq g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.placeEq ℓ g y y _).2]

theorem actApp_2 (g : renamingGroup MixedAlphabetIndex) {δ R : ℝ} (h : StepLogCondition y δ R) : StepLogCondition (A.toGaussianGeometry.actFiltration g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.toGaussianGeometry.stepEqAct, A.toGaussianGeometry.stepEqAct, h1 a]
  · rw [A.toGaussianGeometry.stepEqAct, h2]
    exact SubmoduleSystem.Hom.appEqTop _
  · rw [A.toGaussianGeometry.stepEqAct, h3 a ha]
    exact SubmoduleSystem.Hom.appEqBot _

theorem psiLeEq (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment = A.toGaussianGeometry.actFiltration g y.shiftByNegFirstMoment := by
  show (A.toGaussianGeometry.actFiltration g y).shift (-(A.toGaussianGeometry.actFiltration g y).firstMoment) = _
  rw [A.toGaussianGeometry.subgroupEquivMatrixEq, ← A.toGaussianGeometry.natAbsIdentity_3]
  rfl

theorem isometryDistEqEq_3 (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : radius (A.toGaussianGeometry.actFiltration g y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  rw [psiLeEq]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.toGaussianGeometry.existsFilter g]
  exact (A.toGaussianGeometry.isometryInProof_2 g).dist_eq _ _

theorem subLeDist_27 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment * dist (ν.n ℓ) L2Point.o := by
  have h := ((A.pl ℓ).integralIdentityIdentity y z).2.2.2.2 (ν.n ℓ) L2Point.o (ν.integralIdentity ℓ) (A.pl ℓ).integralIdentityEqZero
  rw [(A.pl ℓ).valueEqZero_16, (A.pl ℓ).valueEqZero_16, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem suppLogLeMul (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.IsFiniteStepGenerated y) :
    -d.suppLog (zMemRange ν c s) y ≤ B * a * radius y.shiftByNegFirstMoment := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) L2Point.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have powNeZero : ∀ ℓ ∈ (zMemRange ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      radius y.shiftByNegFirstMoment * (dist (ν.n ℓ) L2Point.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).distBound_13 y (ν.n ℓ)), logNonneg_38 ℓ]
  have sub : ∑ ℓ ∈ (zMemRange ν c s).supp, dist (ν.n ℓ) L2Point.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (logNonneg_38 ℓ)).trans tot
  have := Finset.sum_le_sum powNeZero
  rw [← Finset.mul_sum] at this
  simp only [ArakelovDegree.suppLog, zMemRange] at *
  nlinarith [d.valueNonneg_4 hy, valueNonneg y.shiftByNegFirstMoment]

theorem univEqSupp (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    maxLeRange d (zMemRange ν c .univ) Λ y - maxLeRange d (zMemRange ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [maxLeRange, ArakelovDegree.suppLog, zMemRange, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem univLeDist (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (maxLeRange d (zMemRange ν c .univ) Λ y - maxLeRange d (zMemRange ν c (Finset.univ.erase i)) Λ y) -
      (maxLeRange d (zMemRange ν c .univ) Λ z - maxLeRange d (zMemRange ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment := by
  rw [univEqSupp, univEqSupp, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment * (dist (ν.n ℓ) L2Point.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (subLeDist_27 ν ℓ y z) (logNonneg_38 ℓ)
          linarith
    _ = size ν c i * dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem valuationBoundBound_8 {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) : adjoinLeSubmodule (coordinatePartition J) ≤ adjoinLeSubmodule (coordinatePartition I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem memMemFilterEq {I : Fin B → Finset MixedAlphabetIndex} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : renamingGroup MixedAlphabetIndex} (hg : g ∈ adjoinLeSubmodule (coordinatePartition (s.biUnion I))) (hy : A.IsFiniteStepGenerated y) :
    maxLeRange d (zMemRange ν c s) Λ (A.toGaussianGeometry.actFiltration g y) = maxLeRange d (zMemRange ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (zMemRange ν c s).supp, g • (zMemRange ν c s).n ℓ = (zMemRange ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (valuationBoundBound_8 (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [maxLeRange, suppLogIdentity_6 d _ fix hy, isometryDistEqEq_3]

theorem ptsLeEval [NeZero B] {I : Fin B → Finset MixedAlphabetIndex} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.LogPrimesLogCondition C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ TendstoFinsetSumCondition A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.suppLog ν z ≤ Λ / 2 * radius z.shiftByNegFirstMoment ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (sizeNonneg ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ TendstoFinsetSumCondition A δ (r * δ), maxLeRange d (zMemRange ν c s) Λ y ≤ B * a * radius y.shiftByNegFirstMoment := fun s y
      hy => by
    have := suppLogLeMul d ν c ha s hy.1
    simp only [maxLeRange]
    nlinarith [valueNonneg y.shiftByNegFirstMoment]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := univLeCard_6 (X := A.M.F)
    ⟨0, fun g => (A.toGaussianGeometry.arithmeticActionLeftMulMatrix g 0).trans (A.toGaussianGeometry.existsFilter g)⟩ hI ⟨z, hz⟩
    (π := L2Filtration.shiftByNegFirstMoment) (fun g y hy => by
      rw [A.toGaussianGeometry.arithmeticActionLeftMulMatrix]
      exact ⟨hy.1.valuationStrictBound g, actApp_2 g hy.2⟩)
    (fun g y => by rw [A.toGaussianGeometry.arithmeticActionLeftMulMatrix, A.toGaussianGeometry.arithmeticActionLeftMulMatrix, psiLeEq]) hΛ hε ha0
    (Ψ := fun s => maxLeRange d (zMemRange ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (rBound_7 (matrixIdentity_7 A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := distBound_152 d (zMemRange ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.toGaussianGeometry.arithmeticActionLeftMulMatrix]; exact memMemFilterEq d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => univLeDist d ν c ha Λ i y w)
  have q0 : q.shiftByNegFirstMoment = 0 := A.valueEqZero_97 q fun g => (A.toGaussianGeometry.arithmeticActionLeftMulMatrix g q).symm.trans (hq g)
  have hMulEqZero_12 : radius y.shiftByNegFirstMoment ≤ dist y.shiftByNegFirstMoment q := by
    have := L2Filtration.distBound_2 (matrixIdentity_7 A) y.shiftByNegFirstMoment q
    rwa [L2Filtration.midEq (matrixIdentity_7 A), q0] at this
  refine ⟨radius y.shiftByNegFirstMoment, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (valueNonneg _) hMulEqZero_12 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [maxLeRange, univEqFinrankIdentity] at h1 h2
    nlinarith [valueNonneg y.shiftByNegFirstMoment]

end CastRingHomSeparableCondition
end ArithmeticProofFramework
