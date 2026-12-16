module

public import P.BinaryFormInterpolation.NodePolynomials.Delta
public import P.BinaryFormInterpolation.NodePolynomials.ENNRealLeMatrix
public import P.BinaryFormInterpolation.NodePolynomials.MatrixBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem aevalNeZero_3 (v : Fin k) : F.metricStrictBound v ≠ 0 := by
  unfold metricStrictBound univErase
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem natAbsIdentity_37 (v : Fin k) :
    F.submoduleRatFunc v = ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.metricStrictBound v) : ℝ) := by
  have hu : (F.metricStrictBound v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.aevalNeZero_3 v)
  have h := FromColsSubTheory.logIdentity_18 hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.metricStrictBound v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.metricStrictBound v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [submoduleRatFunc, h, Nat.cast_natAbs, Int.cast_abs]

theorem padicValIntEqZero {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs) : padicValInt ℓ (F.metricStrictBound v) = 0 := by
  have hu : (F.metricStrictBound v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.aevalNeZero_3 v)
  rw [FromColsSubTheory.asIdealIff hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem deltaNonneg (b : ℕ) (B : ℕ → SaturatedFamily A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta subInProof_95
  exact sub_nonneg.mpr (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe inf_le_left)

theorem unfoldSubmoduleSystem : A.IsStepGenerated F.S :=
  ArithmeticGaussianGeometry.submoduleSystemSub_3 fun v => by
    unfold BinaryForms.mulEqPrime
    exact ArithmeticGaussianGeometry.submoduleSystem fun i => (F.E.fin v).2 _

theorem padicValIntLeMatrix (d : ArakelovDegree A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) ≤
      A.localImageDefect ℓ F.matrixInProof_40 F.S + ∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v +
        ∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.eNNRealLeMatrix ℓ hb finiteIndexInProof_16 hB hfin
  have h2 := F.matrixBound_223 ℓ hb finiteIndexInProof_16 hB hfin
  have hNeInProof : A.localImageDefectENNReal ℓ F.matrixInProof_40 F.S ≠ ⊤ := ArithmeticGaussianGeometry.matrixDistinct (ℓ := ℓ) (d.summable F.matrixInProof_40 F.S F.unfoldSubmoduleSystem)
  have he : ∀ v, 0 ≤ F.padicValIntInProof_3 ℓ v := fun v => by unfold padicValIntInProof_3; positivity
  have hb0Impl : 0 ≤ ∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.deltaNonneg b B v)
  have hc0 : 0 ≤ ∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => ZeroFreeHalfPlane.vAddIffValuation ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal hNeInProof, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hb0Impl,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hb0Impl) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg hb0Impl) hc0)] at h3
  rw [ArithmeticGaussianGeometry.toRealIdentity (ℓ := ℓ)]
  exact h3

theorem deltaLeMatrix (d : ArakelovDegree A) {b : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * F.intermediateFieldFrame) {B : ℕ → SaturatedFamily A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) :
    1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, F.submoduleRatFunc v - 2 * (2 * F.intermediateFieldFrame : ℕ) * ∑ v, F.submoduleRatFunc v * F.delta b B v -
        2 * (2 * F.intermediateFieldFrame : ℕ) * ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
          F.padicValIntLog_3 v ℓ * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.globalImageDefect F.matrixInProof_40 F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs
  have hsub : ∀ v, FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs) (Finset.mem_univ v)
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * iccImage_2 F.intermediateFieldFrame b B -
      2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b)
  have hptImpl : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) -
      ∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v -
      ∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.metricStrictBound v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * iccImage_2 F.intermediateFieldFrame b B) * (padicValInt ℓ (F.metricStrictBound v) : ℝ) -
        Real.log ℓ * (F.padicValIntInProof_3 ℓ v * F.delta b B v) -
        Real.log ℓ * (F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, padicValIntInProof_3]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs, (padicValInt ℓ (F.metricStrictBound v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.padicValIntEqZero hℓ]
    simp
  have elimNode : ∀ v, ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs, (padicValInt ℓ (F.metricStrictBound v) : ℝ) * G v ℓ =
      1 / 2 * iccImage_2 F.intermediateFieldFrame b B * F.submoduleRatFunc v - 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * (F.submoduleRatFunc v * F.delta b B v) -
        2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
          F.padicValIntLog_3 v ℓ * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs, (padicValInt ℓ (F.metricStrictBound v) : ℝ) * G v ℓ =
        (1 / 2 * iccImage_2 F.intermediateFieldFrame b B - 2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.metricStrictBound v) : ℝ)) -
        2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) *
          (F.padicValIntLog_3 v ℓ * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, padicValIntLog_3]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.natAbsIdentity_37 v]
    ring
  have hsum := ArithmeticGaussianGeometry.summableGtLog (d.summable F.matrixInProof_40 F.S F.unfoldSubmoduleSystem)
  calc _ = ∑ v, (1 / 2 * iccImage_2 F.intermediateFieldFrame b B * F.submoduleRatFunc v -
          2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * (F.submoduleRatFunc v * F.delta b B v) -
          2 * ((2 * F.intermediateFieldFrame : ℕ) : ℝ) * ∑ ℓ ∈ FromColsSubTheory.idealNeZero (F.metricStrictBound v).natAbs,
            F.padicValIntLog_3 v ℓ * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * iccImage_2 F.intermediateFieldFrame b B * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) -
          ∑ v, F.padicValIntInProof_3 ℓ v * F.delta b B v -
          ∑ v, F.padicValIntInProof_3 ℓ v * ∑ i ∈ iccImage F.intermediateFieldFrame b, ZeroFreeHalfPlane.valuationIdentity ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => hptImpl ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (elimNode v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.localImageDefect ℓ F.matrixInProof_40 F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.padicValIntLeMatrix d ℓ hb finiteIndexInProof_16 hB hfin]) (differentiableOnEqExp ℓ)
    _ ≤ A.globalImageDefect F.matrixInProof_40 F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (differentiableOnEqExp ℓ) ENNReal.toReal_nonneg

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
