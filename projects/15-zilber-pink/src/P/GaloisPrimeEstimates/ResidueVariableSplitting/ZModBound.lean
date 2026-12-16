module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NatCastZmodValCore
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable (w : PairMemDomUpperData)

theorem coneEqRangeIoi (hW : IooCondition) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n a = rangeIoi_2 n a := by
  unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric rangeIoi_2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hCutEqMin : ZeroFreeHalfPlane.aevalEqRange P (a i) = a i := by
    funext μ
    unfold ZeroFreeHalfPlane.aevalEqRange
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [hCutEqMin]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have hzeroImpl : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := hzeroImpl μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (hzeroImpl μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := hzeroImpl μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem expIdentityLePow_4 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : MixedSampleSpace → ZMod m) (Q : MixedSampleSpace → Fin (q / m)), IsUniformLocal (pairVariables E Q) ∧ ZModCondition_2 ((m : ℝ) / q) E (lieLeNorm X) ∧
      eventProbability (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, hGt_9, -, hpr⟩ := fEqCoeff hm hX (indepGt hX.1)
  refine ⟨E, Q, hGt_9, ⟨submoduleSubmoduleHA hGt_9, le_trans (measureRealMonoSubmoduleLe ?_) hpr⟩, le_trans (measureRealMonoSubmoduleLe ?_) hpr⟩
  · intro ω hNeInProof
    contrapose! hNeInProof
    show E ω = ((lieLeNorm X ω : ℤ) : ZMod m)
    rw [hNeInProof]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω hNeInProof
    contrapose! hNeInProof
    have hvImpl : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := hNeInProof
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast hvImpl

theorem zModIdentity_172 {K : Type} [Field K] (W : GaussianGeometry K) {q m : ℕ} [NeZero q] [NeZero m] (E : MixedSampleSpace → ZMod m)
    (Q : MixedSampleSpace → Fin (q / m)) :
    entropyFiltration W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = entropyFiltration W (pairVariables E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [pairVariables, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have hvImpl := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at hvImpl
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) hvImpl
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) hvImpl
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [pairVariables, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem PairMemDomUpperData.matrixEqCone_3 (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hEZ : Indep E Z) : conePairing (entropyFiltration (w.A.res P) (pairVariables E Z)) (w.coneImpl P n a E) = ZeroFreeHalfPlane.Cone.eNNRealLeMetric P n a := by
  unfold PairMemDomUpperData.coneImpl
  rw [dif_pos hP]
  have hL : Loc (pairVariables E Z) := Loc.evalEqZero hEZ.1 hEZ.2.1
  rw [← (w.core P).rangeStepEq hL, ((w.core P).isometryDistEqEq_2 _ _).1]
  exact ZeroFreeHalfPlane.Cone.matrixIdentity_72 (w.sys P hP) ha hE hEZ

theorem mulBoundInProof_23 {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : binEntropyBound τ₀ T ≤ 2 * e / T := by
  have hT0Impl : 0 < T := by linarith
  have hEBound : e * T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ hT0Impl]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := binEntropyLeMul_2 h0 hτ2
  have hMulBound_29 : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ hT0Impl.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold binEntropyBound
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.zModBound_3 {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm X) →
      dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) ≤ sc.e) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) ≤ sc.e ∧
      |conePairing (entropyFiltration (w.A.res P) X) (w.coneImpl P sc.n a E) - rangeIoi_2 sc.n a| ≤
        (radius (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have he1 := sc.addLeLog
  have hT0Impl : 0 < sc.T := by linarith
  have hτ := sc.valuePos_2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hPropDecidable : sc.lo ≤ P := (sc.existsComputableEffectiveCase P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPY _
  have prodMulDistribHprod := J.hat
  have hAddEqLeTrans := sc.hPowBound_2
  have hEBound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hT0Impl] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hmqImpl : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, polynomialNode, hGt_9, idealSpan_49, hFinrankBoundIdentity⟩ := expIdentityLePow_4 hX hmqImpl
  have inlInProof_57 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (idealSpan_49.mono inlInProof_57), ?_⟩
  have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  have hIndepEqIndepIff_3 : Indep E polynomialNode := (indepIff.mp hGt_9).2.2
  have hResEqMatrixIdentity := w.matrixEqCone_3 P naturalInProof_35 J.of_applyInProof (submoduleSubmoduleHA hGt_9) hIndepEqIndepIff_3
  rw [coneEqRangeIoi w.fueterPolyaConjectureStatement P J.of_applyInProof.1 J.supp hPropDecidable, ← zModIdentity_172 (w.A.res P) E polynomialNode] at hResEqMatrixIdentity
  have hLocEqDec : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polynomialNode ω : ℕ) : ℕ) : ZMod q)) :=
    hGt_9.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.hCardBound
  have hDivLeIffIdentity : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ hT0Impl]; nlinarith
  have hr4 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) hDivLeIffIdentity 4
  have hPowEqBy_71 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have hAnalyticOnNhdEqHdiff := distLeMul_3 (w.A.res P) hX.1 hLocEqDec hFinrankBoundIdentity hPowEqBy_71 hcard
  have hfsImpl := mulBoundInProof_23 hT he he1 (by positivity) (le_trans inlInProof_57 hAddEqLeTrans)
  have hnc : radius (w.coneImpl P sc.n a E) ≤ radius (J.Y X) + sc.e := by
    have htriImpl := dist_triangle (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) 0
    have h1Impl : dist (w.coneImpl P sc.n a E) (w.A.reduceFiltration P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (idealSpan_49.mono inlInProof_57)
    have hr : radius (w.A.reduceFiltration P (J.Y X)) = radius (J.Y X) := ArithmeticGaussianGeometry.resIdentity_3 P _
    have hc0 : radius (w.coneImpl P sc.n a E) = dist (w.coneImpl P sc.n a E) 0 := rfl
    have hr0 : radius (w.A.reduceFiltration P (J.Y X)) = dist (w.A.reduceFiltration P (J.Y X)) 0 := rfl
    linarith
  have habs := ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 (w.coneImpl P sc.n a E) (entropyFiltration (w.A.res P) X)
    (entropyFiltration (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polynomialNode ω : ℕ) : ℕ) : ZMod q))
  rw [matrixIdentity (w.coneImpl P sc.n a E), matrixIdentity (w.coneImpl P sc.n a E), hResEqMatrixIdentity] at habs
  have hd : dist (entropyFiltration (w.A.res P) X)
      (entropyFiltration (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polynomialNode ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * binEntropyBound ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := hAnalyticOnNhdEqHdiff
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have hMatrixNonneg : 0 ≤ radius (J.Y X) + sc.e := by have := valueNonneg (J.Y X); linarith
  calc _ ≤ radius (w.coneImpl P sc.n a E) * dist (entropyFiltration (w.A.res P) X)
        (entropyFiltration (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (polynomialNode ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (radius (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg hMatrixNonneg

end ZeroFreeHalfPlane
