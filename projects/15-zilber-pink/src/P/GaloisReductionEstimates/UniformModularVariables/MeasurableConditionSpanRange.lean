module
public import P.LogMeasureWeights.InterlacedWeightRecursion.HuDist
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.GaloisReductionEstimates.LiftingModels.Surjective
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

def MeasurableConditionSpanRange (S : PrimePowerFiltrationSystem D) (n : ℕ) (I₀ : Finset MixedAlphabetIndex) (E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, MeasurableCondition n a → MeasurableCondition n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, DistSubmoduleSizeCondition I₀ η (spanRange S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ spanRange S n c (E 1))

theorem metricClosedBall {X : Type*} [MetricSpace X] [IsCompleteCAT0 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    IsCompleteCAT0.IsClosedConvexNonempty (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := IsCompleteCAT0.dist_sq_geodesicPoint_le y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have ht0Impl : 0 ≤ t := ht.1
  have ht1Impl : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg ht0Impl ht1Impl) (sq_nonneg _)
  have hsq : dist x (IsCompleteCAT0.geodesicPoint y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 ht1Impl, mul_le_mul_of_nonneg_left hz2 ht0Impl]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

theorem binEntropyBound_7 {n : ℕ} {Dv : MixedSampleSpace → ZMod (p ^ n)} (hD : Loc Dv) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : eventProbability (fun o => Dv o ≠ 0) ≤ 4 * τ) :
    H Dv ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := binEntropyBound_2 hD (0 : ZMod (p ^ n))
  have hq0Impl : 0 ≤ eventProbability (fun o => Dv o ≠ 0) := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (eventProbability fun o => Dv o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hq0Impl, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have differentiableOnEqExp : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq differentiableOnEqExp]

theorem sqrtBinEntropy (S : PrimePowerFiltrationSystem D) {n : ℕ} {I₀ : Finset MixedAlphabetIndex} {V : Fin 2 → MixedSampleSpace → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set MixedAlphabetIndex)) {E : Fin 2 → MixedSampleSpace → ZMod (p ^ n)} {τ : ℝ} (hE : SubmoduleCondition_2 τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) :
    MeasurableConditionSpanRange S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold MeasurableConditionSpanRange
  intro a c ha hc hab hcb v
  have hAlgebraMapIdentity_20 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : IsUniformLocal (pairVariables (E 0) (E 1)) := coordGt_2.1 (hAlgebraMapIdentity_20 ▸ hE.1)
  set L : MixedSampleSpace → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with hLdef
  have hL : IsUniformLocal L := (hP.addGt fun y => (v : ZMod (p ^ n)) * y).computableGt
  have hE1 : IsUniformLocal (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have hValueNonneg_57 : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ hLamBound_3
  have inlInProof_57 : 0 ≤ τ := le_trans (AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _) (hE.2 0)
  have hZModGt : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have homogeneousComponentMemMove : ∀ g : mixedRenamingGroup, moveVar g (submoduleSize I₀) = submoduleSize I₀ → ∀ α,
      eventProbability (fun o => E α o ≠ moveVar g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have hVg : moveVar g (V α) = V α := ILeSqrtOfSqLeTheory.locEqZ (ILeSqrtOfSqLeTheory.submoduleSize_2 (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun hVg o
    have hloc : Loc (fun o => E α o ≠ submoduleInProof_2 (p ^ n) (V α) o) :=
      AbsSubLeExpectEqSumDivCardTheory.locGt (hZModGt α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : eventProbability (fun o => moveVar g (E α) o ≠ submoduleInProof_2 (p ^ n) (V α) o) =
        eventProbability (fun o => E α o ≠ submoduleInProof_2 (p ^ n) (V α) o) := by
      rw [← locIdentity_2 g hloc]
      congr 1
      funext o
      simp only [moveVar, Function.comp_apply, submoduleInProof_2, hV']
    calc eventProbability (fun o => E α o ≠ moveVar g (E α) o)
        ≤ eventProbability (fun o => E α o ≠ submoduleInProof_2 (p ^ n) (V α) o) + eventProbability (fun o => moveVar g (E α) o ≠ submoduleInProof_2 (p ^ n) (V α) o) :=
          AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have hmodImpl : ∀ {b : ℕ → ℝ → ℝ≥0}, MeasurableCondition n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : MixedSampleSpace → ZMod (p ^ n)}, IsUniformLocal F → IsUniformLocal F' → eventProbability (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (spanRange S n b F) (spanRange S n b F') ≤ 4 * ϱ * √B := by
    intro b hb hMem_46 F F' hF hF' hq
    have hle : Le (spanRange S n b) fun E => ϱ.toNNReal • entropyFiltration W E :=
      Cone.spanRangeGt S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, hValueNonneg_57]; exact hMem_46 0 μ
    have h := distLeAdd (Cone.spanRange_4 S hb).eqv (valuationIffComap.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := AbsSubLeExpectEqSumDivCardTheory.locGt hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (binEntropyBound_7 hloc hτ hq)
    rw [hValueNonneg_57] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have hkeyImpl : ∀ g : mixedRenamingGroup, moveVar g (submoduleSize I₀) = submoduleSize I₀ →
      dist (spanRange S n a L ⊞₂ spanRange S n c (E 1)) (g • (spanRange S n a L ⊞₂ spanRange S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := homogeneousComponentMemMove g hg 0
    have h1 := homogeneousComponentMemMove g hg 1
    rw [isometrySmulLipschitzWithEq, (Cone.spanRange_4 S ha).eqv g L hL, (Cone.spanRange_4 S hc).eqv g (E 1) hE1]
    have hqL : eventProbability (fun o => L o - moveVar g L o ≠ 0) ≤ 4 * τ := by
      calc eventProbability (fun o => L o - moveVar g L o ≠ 0)
          ≤ eventProbability (fun o => E 0 o ≠ moveVar g (E 0) o) + eventProbability (fun o => E 1 o ≠ moveVar g (E 1) o) :=
            AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun o h0Impl h1Impl h => h (by
              have e0 := not_not.1 h0Impl
              have e1 := not_not.1 h1Impl
              simp only [hLdef, moveVar, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have hq1Impl : eventProbability (fun o => E 1 o - moveVar g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : eventProbability (fun o => E 1 o - moveVar g (E 1) o ≠ 0) = eventProbability (fun o => E 1 o ≠ moveVar g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (spanRange S n a L ⊞₂ spanRange S n c (E 1))
          (spanRange S n a (moveVar g L) ⊞₂ spanRange S n c (moveVar g (E 1)))
        ≤ dist (spanRange S n a L) (spanRange S n a (moveVar g L)) +
            dist (spanRange S n c (E 1)) (spanRange S n c (moveVar g (E 1))) := distBound _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (hmodImpl ha hab hL (hL.locInProof g) hqL) (hmodImpl hc hcb hE1 (hE1.locInProof g) hq1Impl)
      _ = 8 * ϱ * √B := by ring
  have hValueNonneg_21 : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, hJImpl⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    hJImpl.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have algebraMapInProof_150 : DependsOn L ((I₀ ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [hLdef] using h
  have hDependsOnIdentity_15 : DependsOn (E 1) ((I₀ ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have hdT : DependsOn (submoduleSize I₀) ((I₀ ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    (ILeSqrtOfSqLeTheory.dependsOnSubmoduleSize I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hlive : RenamingDisjointCondition (I₀ ∪ J) (spanRange S n a L ⊞₂ spanRange S n c (E 1)) :=
    (isClosedInProof (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.spanRange_4 S ha).eqv.aevalEqU hL).renamingZIdentity algebraMapInProof_150) _
      (((Cone.spanRange_4 S hc).eqv.aevalEqU hE1).renamingZIdentity hDependsOnIdentity_15)
  have hmem := DependsOnIndATheory.aMembership_9 (I₀ := ∅) (Finset.disjoint_empty_right _) hdT hlive
    (metricClosedBall _ hValueNonneg_21) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact hkeyImpl g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end ZeroFreeHalfPlane
