module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SumEqLog
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.StepLeNatAbs
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.Matrix
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NatAbsLeMatrixZMod
public import P.RationalPointApproximation.StepIntegrals.MatrixIdentity
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.LogLeMax

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation.NodeSumRangeReflectTheory

namespace NodeInjInjectiveNodeData

set_option maxHeartbeats 800000 in
theorem sumLeLog_9 : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (F : NodeInjInjectiveNodeData A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.endInProof + 1 / 2 * ∑ v, F.submoduleRatFunc v * radius (F.logDetEqMax v) ^ 2 -
          A.globalImageDefect F.matrixInProof_40 F.S + C * k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.intermediateFieldFrame : ℕ) * Real.log (2 * a * H * k * (2 * F.intermediateFieldFrame : ℕ)) := by
  obtain ⟨RangeStepCondition_2, hG⟩ := degLeLog
  refine ⟨max RangeStepCondition_2 0 + 5, fun A d k F a H ha hH elimNode hu => ?_⟩
  have hk2Impl : 2 ≤ k := F.two_le
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have lamInProof_78 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hNode : 1 ≤ F.intermediateFieldFrame := F.hOneBound_6
  obtain ⟨finsuppStrictBound⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := nodeInProof_3 F ha hu finsuppStrictBound
  have hConstantCoeffEqZero_3 : atTopElim (F.mvPolynomialEqAeval a finsuppStrictBound) ≠ 0 := hp0.1
  have hNatDegreeEqNatDegreeComp := F.E.toData.stepIdentityUnusedVariablesEq hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log 4 +
      RangeStepCondition_2 * (k * (2 * F.intermediateFieldFrame) : ℕ) * Real.log (2 * (k * (2 * F.intermediateFieldFrame) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.globalImageDefect F.matrixInProof_40 F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.intermediateFieldFrame),
        ((2 * F.intermediateFieldFrame - j : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank ((F.E.z v).step ((F.intermediateFieldFrame : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
      -d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)))).step ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), matrixZModLog F a n (F.mvPolynomialNeZero_3 c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have hmapImpl : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), d.deg ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)))).step
          ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.submoduleEqStep ha hu c n).1]
    rw [hmapImpl, F.torEqMatrix_2 d ha hu c, degEqSum_2 F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), matrixZModLog F a n (F.mvPolynomialNeZero_3 c n) ≤ ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
        (F.E.matrixZMod ((k * (2 * F.intermediateFieldFrame)) - n) * Real.log (F.rangeFilter_28 a c n) +
          A.globalImageDefect (monomialRow (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)) ((k * (2 * F.intermediateFieldFrame)) - n)) (F.E.sections ((k * (2 * F.intermediateFieldFrame)) - n))) :=
      Finset.sum_le_sum fun n _ => matrixZModBound_5 F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), matrixZModLog F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sumIdentity_428 F (k * (2 * F.intermediateFieldFrame)) (fun n w => matrixZModLog F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), -d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a (F.mvPolynomialNeZero_3 c n)))).step
        ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) :=
      (sumIdentity_428 F (k * (2 * F.intermediateFieldFrame)) (fun n w => -d.deg ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))).step
        ((F.E.sumR : ℝ) - (((k * (2 * F.intermediateFieldFrame)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (degIdentity_14 F d ha hu w).symm)
    linarith
  rw [sumEqLog_4 F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = radius ((F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a finsuppStrictBound))).shift F.E.sumR) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have hM0Impl := F.natAbsEqMatrixZMod hp0
  have hM1 := F.matrixZModLeNatAbs hp0
  have hM2 := F.natAbsLeMatrixZMod hp0
  rw [← hy] at hM0Impl hM1 hM2
  have hbasisInr := F.matrixIdentity_740 hConstantCoeffEqZero_3
  rw [hNatDegreeEqNatDegreeComp, ← hy] at hbasisInr
  have hip : ∀ v, conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) ≤ radius (F.logDetEqMax v) * y ∧
      conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) ≤
        (2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ) := fun v => by
    have h := F.matrixLeNatAbs v hConstantCoeffEqZero_3
    rw [hNatDegreeEqNatDegreeComp, ← hy] at h
    exact h
  have hLogIdentity_399 : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hk0Impl.ne', Real.log_exp]
  have hL1Impl : 1 ≤ Real.log (Real.exp 1 * k) := by rw [hLogIdentity_399]; linarith [Real.log_nonneg hk1Impl]
  have hKn : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n := fun v =>
    Finset.sum_nonneg fun n _ => F.valueNonneg_23 v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n -
      ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) ≤
      (k : ℝ) / 2 * radius (F.logDetEqMax v) ^ 2 + 2 * k * (2 * F.intermediateFieldFrame : ℕ) := fun v => by
    have h1 := F.sumLeMatrix_2 v
    have h2 := (hip v).1
    have q : radius (F.logDetEqMax v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * radius (F.logDetEqMax v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * radius (F.logDetEqMax v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * radius (F.logDetEqMax v) ^ 2 - (radius (F.logDetEqMax v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * radius (F.logDetEqMax v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have hEqInProof_36 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.submoduleRatFunc v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, univIdentity]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have hvImpl : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n -
      F.submoduleRatFunc v * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) ≤
      ((k : ℝ) - 1) * Real.log a * conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) +
        F.submoduleRatFunc v * ((k : ℝ) / 2 * radius (F.logDetEqMax v) ^ 2 + 2 * k * (2 * F.intermediateFieldFrame : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ)) := fun v => by
    rw [hEqInProof_36 v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n ≤
        ((k : ℝ) - 1) * Real.log a * conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) :=
      mul_le_mul_of_nonneg_left (F.sumLeMatrix_2 v) (mul_nonneg (by linarith) lamInProof_78)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ)) :=
      mul_le_mul (F.univLeLog v) ((F.sumLeMatrix_2 v).trans (hip v).2) (hKn v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (valueNonneg_39 F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hvImpl v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n -
      F.submoduleRatFunc v * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), F.zilberPinkHeightsIdentity v n -
      (∑ v, F.submoduleRatFunc v) * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) : ℝ) / k - 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.submoduleRatFunc v * ((k : ℝ) / 2 * radius (F.logDetEqMax v) ^ 2 + 2 * k * (2 * F.intermediateFieldFrame : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.submoduleRatFunc v * radius (F.logDetEqMax v) ^ 2 + 2 * k * (2 * F.intermediateFieldFrame : ℕ) * ∑ v, F.submoduleRatFunc v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have t3Impl : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, t3Impl, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.intermediateFieldFrame), ((2 * F.intermediateFieldFrame - j : ℕ) : ℝ) * FiniteMassSubmoduleSystem.rank ((F.E.z v).step ((F.intermediateFieldFrame : ℝ) - j)) ≤
      1 / 2 * ∑ v, radius (F.logDetEqMax v) ^ 2 + k * F.intermediateFieldFrame := by
    calc _ ≤ ∑ v, (1 / 2 * radius (F.logDetEqMax v) ^ 2 + (F.intermediateFieldFrame : ℝ)) :=
          Finset.sum_le_sum fun v _ => stepLeNatAbs (F.arrIdentityIdentity v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hBoundedDegreeIdentity := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX lamInProof_78) hk0Impl.le
  have hSE : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) =
      ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) -
      ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have hLogBound_107 : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h hk0Impl.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 lamInProof_78
    linarith
  have hLogIdentity_305 : (k : ℝ) * (Real.log a * F.endInProof) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, radius (F.logDetEqMax v) ^ 2) := by
    rw [hbasisInr]
    field_simp
  have hSLImpl : ∑ v, F.submoduleRatFunc v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.submoduleRatFunc v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => lamLeExp F hH elimNode v
      _ = _ := by simp
  have naturalInProof_42 := mul_le_mul_of_nonneg_left (logLeMax RangeStepCondition_2 (by omega : 1 ≤ k) hNode ha hH hSLImpl) hk0Impl.le
  rw [one_div, inv_mul_le_iff₀ hk0Impl]
  have intermediateFieldEqSubmodule : ∑ w, d.D (F.E.ringHomBound (atTopElim (F.mvPolynomialEqAeval a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.intermediateFieldFrame)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.matrixZMod (k * (2 * F.intermediateFieldFrame) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, conePairing (F.logDetEqMax v) ((F.E.saturatedFiltration.fiber ((F.node v : ℚ), 1)).shift F.E.sumR) +
        ((k : ℝ) / 2 * ∑ v, F.submoduleRatFunc v * radius (F.logDetEqMax v) ^ 2 + 2 * k * (2 * F.intermediateFieldFrame : ℕ) * ∑ v, F.submoduleRatFunc v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.intermediateFieldFrame : ℕ) * ((k * (2 * F.intermediateFieldFrame)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have leSupLeftLeRflMem : (k : ℝ) * K0 ≤ k * (k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log 4 +
      RangeStepCondition_2 * (k * (2 * F.intermediateFieldFrame) : ℕ) * Real.log (2 * (k * (2 * F.intermediateFieldFrame) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.globalImageDefect F.matrixInProof_40 F.S + k * (Real.log a * (1 / 2 * ∑ v, radius (F.logDetEqMax v) ^ 2 + k * F.intermediateFieldFrame)) := by
    rw [hK0]; linarith only [hBoundedDegreeIdentity]
  linarith only [intermediateFieldEqSubmodule, leSupLeftLeRflMem, hLogBound_107, hLogIdentity_305, naturalInProof_42]

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
