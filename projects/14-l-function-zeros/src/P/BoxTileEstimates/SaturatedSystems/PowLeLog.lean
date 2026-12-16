module
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog3
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries2
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.BoxTileEstimates.SaturatedSystems.CoefficientNormLeTrans

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private theorem measurableConditionOfApply_2 {n m : ℕ} {g : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : MeasurableCondition m a) (ha1Impl : ∀ j μ, a j μ ≤ 1) (hon : g.LamCondition a) :
    MeasurableCondition m (fun j μ => f (a j μ)) ∧ MeasurableCondition n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.LamCondition (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : MeasurableCondition m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (ha1Impl j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem xLePow_20 {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem mulPos_18 {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, hk1Impl, hk2Impl⟩ := xLePow_20 hX
  push_cast at h
  have eqvInProof_52 : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast hk1Impl, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have hA0Impl : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right hk2Impl hA0Impl
      _ ≤ 2 ^ e' := h

private theorem powBoundInProof_1405 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hT0Impl : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hxdef]
  have hx0 : 0 ≤ x := hxdef ▸ Real.rpow_nonneg hT0Impl _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl]
    norm_num
  have hPowLeX_3 : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem powLeLog_19 (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g → SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AtTopMeasureCondition sc q' a) (J' : w.AtTopMeasureCondition sc q' fun m μ => a m μ - 1 / 2),
      CondSuccCondition (univCard (1 / 2) J.toNeZeroSubmoduleZModDigitsData.toFamImpl) J'.toNeZeroSubmoduleZModDigitsData.toFamImpl (ResidueFamilyEstimates.oneInProof sc 4) := by
  obtain ⟨cH, hH⟩ := ArtinLSeries.ResidueFamilyEstimates.existsNeZeroLog_7
  obtain ⟨cG, hG⟩ := ArtinLSeries.MatrixDimDimData.logLeArtinLSeries hdropHyp
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hdropHyp ce
  obtain ⟨cc, hcF, hMinLeMinRight, h10Impl⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have rangeConst : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW hCoeffMemSubring hByIdentity he a m hm ha ha1Impl hon l L hAlgebraMapEqLL hexpImpl hIcoInclusion q q' _ _ minLeMinRight_4 hMulEqLinearCombination differentiableOnEqExp minLeMinRight_7 J J'
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 ≤ sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hW.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMulEqLeMulOfOneLeLeft_2 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl hAddBound_15
  have hPowEqPowLtOne := logBound_36 sc
  have hPowEqOneLePow_60 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have hValueNonneg_58 : 0 ≤ sc.Y ^ sc.n := by linarith
  have hExpEqLogLeIffLeExp : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have hOneLeIffNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLogIdentity_15 : 0 ≤ Real.log q' := Real.log_nonneg hOneLeIffNeZeroIdentity_2
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have finsuppSingle_53 := powBoundInProof_1405 hByIdentity.1
  have logInProof_150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogIdentity_301 : Real.log q' ≤ sc.T / 4 := by linarith
  have hLogEqBy_159 : Real.log q ≤ sc.T := by linarith
  have hLogIdentity_387 : Real.log q' ≤ sc.T := by linarith
  have hPowIdentity_850 : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul hExpEqLogLeIffLeExp (pow_le_pow_left₀ hT0Impl hMulEqLeMulOfOneLeLeft_2 cc) (by positivity) hValueNonneg_58
      _ ≤ q' := minLeMinRight_7
  have hExpBound_10 : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ coefficientNormInProof h10Impl
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := hPowIdentity_850
  have realInProof_54 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ coefficientNormInProof)
    linarith
  have hMulIdentity_417 : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have hMulEqBy_145 : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [hMulIdentity_417]; exact le_mul_of_one_le_left (by linarith) hq1Impl
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [hMulIdentity_417]; exact mul_le_mul_of_nonneg_left hExpBound_10 (by linarith)
  have hLogIdentity_22 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hMulIdentity_417, Real.log_mul (lt_of_lt_of_le one_pos hq1Impl).ne' (lt_of_lt_of_le one_pos hOneLeIffNeZeroIdentity_2).ne']
    linarith
  have hLogIdentity_310 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have hNeZeroMeasurableCondition : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], MeasurableCondition sc.n b → g.LamCondition b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.AtTopMeasureCondition sc Q b) := by
    intro b Q _ hb hbt hb1 hQ logInProof_156
    exact hF w sc g (coefficientNormOneLePow hcF hW) ((pow_le_pow_right₀ logInProof_149 hcF).trans hCoeffMemSubring) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 hcF) hValueNonneg_58).trans (minLeMinRight_7.trans hQ)) logInProof_156
  have hNeZeroMeasurableCondition_2 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], MeasurableCondition m b → (∀ j μ, b j μ ≤ 1) →
      g.LamCondition b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : ArtinLSeries.NeZeroFamZModCellData w sc Q b, ArtinLSeries.ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro b Q _ hb hb1 hbt hbw hQ logInProof_156
    exact hG w sc g hR ((pow_le_pow_right₀ logInProof_149 rangeConst).trans hCoeffMemSubring) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L hAlgebraMapEqLL (by exact_mod_cast hexpImpl) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) logInProof_156
  have hMeasurableConditionIdentity_14 : MeasurableCondition sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨hMinLeMinRight_6, hMinLeMinRight_14, hMinLeMinRight_9, hMinLeMinRight_2, hMinLeMinRight_12⟩ := measurableConditionOfApply_2 (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha ha1Impl hon
  obtain ⟨-, hMinLeMinRight_8, hMinLeMinRight_11, hMinLeMinRight_3, -⟩ := measurableConditionOfApply_2 (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha ha1Impl hon
  have hMinEqBy_4 : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨hMinLeMinRight_4, hMinLeMinRight_10, hMinLeMinRight_7, hMinLeMinRight_5, hMinLeMinRight_13⟩ := measurableConditionOfApply_2 (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) hMinEqBy_4
    hm ha ha1Impl hon
  have hMinIdentity_9 : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ coefficientNormInProof)
  have hPowEqBy_232 : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ coefficientNormInProof hMinLeMinRight
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have h6Impl : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left h6Impl (by positivity)
      _ ≤ q' := hPowIdentity_850
  obtain ⟨d, hd0Impl, hDLtQ, hDerivativeIdentity_3, hdA⟩ := mulPos_18 minLeMinRight_4 hX1 (one_le_pow₀ coefficientNormInProof) hPowEqBy_232
  have : NeZero d := ⟨hd0Impl.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have hLeTransIdentity_141 : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)) hdA
  have hPowIdentity_951 : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := hDerivativeIdentity_3.trans hLeTransIdentity_141
  have hLogEqBy : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast hd0Impl) hLeTransIdentity_141).trans hLogIdentity_301
  have hMinIco : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i :=
    fun j μ h => hIcoInclusion j μ (hMinLeMinRight_12 j μ h)
  have hMinEqBy_2 : Nonempty (w.AtTopMeasureCondition sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [hMinIdentity_9]
    exact hNeZeroMeasurableCondition _ q hMinLeMinRight_10 hMinLeMinRight_5 hMinLeMinRight_7 realInProof_54 hLogEqBy_159
  have hArtinLSeriesMin : ∃ ζ : ArtinLSeries.NeZeroFamZModCellData w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      ArtinLSeries.ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    rw [hMinIdentity_9]
    exact hNeZeroMeasurableCondition_2 _ q' hMinLeMinRight_4 hMinLeMinRight_7 hMinLeMinRight_5 (fun j μ h => hIcoInclusion j μ (hMinLeMinRight_13 j μ h)) hPowIdentity_951 hLogIdentity_301
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) hByIdentity (by norm_num) hDLtQ hdA
    hMulEqLinearCombination logInProof_150 (hNeZeroMeasurableCondition a q hMeasurableConditionIdentity_14 hon ha1Impl realInProof_54 hLogEqBy_159) (hNeZeroMeasurableCondition _ q hMinLeMinRight_14 hMinLeMinRight_2 hMinLeMinRight_9 realInProof_54 hLogEqBy_159)
    (hNeZeroMeasurableCondition _ q hMinLeMinRight_8 hMinLeMinRight_3 hMinLeMinRight_11 realInProof_54 hLogEqBy_159) (hNeZeroMeasurableCondition_2 _ d hMinLeMinRight_6 hMinLeMinRight_9 hMinLeMinRight_2 hMinIco hDerivativeIdentity_3 hLogEqBy)
    (Q₂ := q * q') hQ₂ hLogIdentity_22 (hNeZeroMeasurableCondition a (q * q') hMeasurableConditionIdentity_14 hon ha1Impl hMulEqBy_145 hLogIdentity_310)
    (hNeZeroMeasurableCondition _ (q * q') hMinLeMinRight_14 hMinLeMinRight_2 hMinLeMinRight_9 hMulEqBy_145 hLogIdentity_310) hMinEqBy_2 hArtinLSeriesMin
    (hNeZeroMeasurableCondition _ q' hMinLeMinRight_14 hMinLeMinRight_2 hMinLeMinRight_9 le_rfl hLogIdentity_387) J J'

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory
