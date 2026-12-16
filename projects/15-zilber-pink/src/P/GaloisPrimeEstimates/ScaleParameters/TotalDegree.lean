module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.FoldrLeAdd
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.GaloisPrimeEstimates.ScaleParameters.NameSpanChartKindDataMono
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.AddMonoidAlgebraCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.spanGtDist {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.A.M.F) (c : ι → ℝ≥0) (ω : TotalDegreeRegularCondition) {R₀ B₀ e₀ e₁ S : ℝ} (hx0 : ∀ i ∈ s, (x i).firstMoment = 0)
    (hx : ∀ i ∈ s, w.IsHomogeneousSubalgebraCondition (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (hOneBound_35 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    w.IsHomogeneousSubalgebraCondition (boxSum s fun i => c i • x i) (2 * S) (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (20 * N * e₀) ∧
      ω.EvalGtNcardCondition e₁ fun P => dist (w.A.reduceFiltration P (boxSum s fun i => c i • x i)) (boxSum s fun i => c i • w.A.reduceFiltration P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + 2000 * N * S * Real.log (2 * S / e₀) with hPInProof_3
  set m := 2000 * S * Real.log (2 * S / e₀) with hMEqAdd
  have inlInr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have frameInProof_2 : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have hToList : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have realInProof_33 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) hNpos.le
  have h8Impl : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos hNpos 2)
  have hK : 0 < K := by rw [hLogIdentity_4]; exact div_pos (pow_pos he₁ 2) h8Impl
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have hH0 : 0 ≤ H := by rw [hPInProof_3]; nlinarith
  have hex : ∀ i, ∃ y : w.A.M.F, i ∈ s → (w.A.IsFiniteStepGenerated y ∧ StepLogCondition y e₀ (R₀ + 2 * e₀) ∧ w.d.D y ≤ B₀ ∧
      |y.firstMoment| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.heightLeDist (w.valueNonnegFin (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨submoduleZMod_11, divisorsImageInr, IdealBindTheory, hSubmoduleZModDetLaw_2, detLaw, hSubmoduleZModDetLaw⟩ := w.foldrLeAdd ω z (fun i => c i • x i) (H := H) (K := K) (m := m)
    (B₀ := B₀) (e₀ := e₀) he₀ hToList hR₁ realInProof_33 hK rfl (le_of_eq (by rw [hPInProof_3]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).shiftByNegFirstMoment, ?_, ?_⟩, ?_⟩
  · have hr : StepCondition ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold StepLogCondition at divisorsImageInr
      unfold StepCondition
      exact ⟨divisorsImageInr.2.1, divisorsImageInr.2.2⟩
    refine (IsRat.isMaximalIffAlgebraMap w.bGt submoduleZMod_11 hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) realInProof_33
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := IdealBindTheory
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [hPInProof_3, hMEqAdd]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).shiftByNegFirstMoment ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (boxSum s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ detLaw
          rw [TranscendentalAevalCondition.distIdentity_7 (subEqOne w.A)]
          exact hSubmoduleZModDetLaw_2
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have hNNRealEqBy : √(8 * S * K) = e₁ / N := by
      rw [hLogIdentity_4, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', hNpos.ne']]
      exact Real.sqrt_sq (div_pos he₁ hNpos).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have hSmoothHypersurfacesEqIdx : (s.toList.length : ℝ) * (H / (K * ω.Λ)) ≤ e₁ := by
      have hMulEqLtOfLtOfLe : 0 < K * ω.Λ := mul_pos hK ω.hValuePos_5
      refine le_trans (mul_le_mul_of_nonneg_right hcard (div_nonneg hH0 hMulEqLtOfLtOfLe.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ hMulEqLtOfLtOfLe, hLogIdentity_4,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h8Impl]
      have : (N : ℝ) * H * (8 * S * N ^ 2) = 8 * S * N ^ 3 * H := by ring
      rw [this]
      linarith
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hSubmoduleZModDetLaw hSmoothHypersurfacesEqIdx fun P _ hP => ?_
    have h1 : dist (w.A.reduceFiltration P (boxSum s fun i => c i • x i)) (w.A.reduceFiltration P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.distBound_9 P _ _).trans ?_
      rw [dist_comm]
      exact detLaw
    have h3 : dist ((s.toList.map fun i => w.A.reduceFiltration P (z i)).foldr (· ⊞₂ ·) 0)
        (boxSum s fun i => c i • w.A.reduceFiltration P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (boxSum s fun i => w.A.reduceFiltration P (z i)) _ ≤ _
      refine (distBound_7 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.A.reduceFiltration P (z i)) (c i • w.A.reduceFiltration P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← ArithmeticGaussianGeometry.resIdentity]
            exact (w.distBound_9 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ hNpos).le
        _ = e₁ := by field_simp
    rw [hNNRealEqBy] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.A.reduceFiltration P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.A.reduceFiltration P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem PairMemDomUpperData.logEqSpan {ω : TotalDegreeRegularCondition} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData ω q n (a i) R₀ B₀ e₀ τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, MeasurableCondition n (a i)) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hOneBound_35 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = boxSum s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have inlInr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : IsUniformLocal X) => w.spanGtDist s hs hN (fun i => (J i).Y X) c ω
    (fun i _ => (J i).mean X hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ hOneBound_35 he₁ hS hΛ
  refine ⟨{ Y := fun X => boxSum s fun i => c i • (J i).Y X
            eqv := ?_
            mean := fun X hX => w.spanEqZero_2 s c _ fun i _ => (J i).mean X hX
            fix := ?_
            approx := fun X hX => (hsum X hX).1.mono (w := w) le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • boxSum s (fun i => c i • (J i).Y E) = boxSum s fun i => c i • (J i).Y (moveVar g E)
    rw [spanIdentity_2]
    exact congrArg (boxSum s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • boxSum s (fun i => c i • (J i).Y X) = boxSum s fun i => c i • (J i).Y X
    rw [spanIdentity_2]
    exact congrArg (boxSum s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem ω s (fun _ => ε₀)
      (fun i P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 τ E (lieLeNorm X) → dist (w.A.reduceFiltration P ((J i).Y X)) (w.coneImpl P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hallImpl (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      show dist (w.A.reduceFiltration P (boxSum s fun i => c i • (J i).Y X)) (w.coneImpl P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.sumEqY P s a c ha hE.1]
      have h3 : dist (boxSum s fun i => c i • w.A.reduceFiltration P ((J i).Y X)) (boxSum s fun i => c i • w.coneImpl P n (a i) E) ≤
          s.card * e₀ := by
        refine (distBound_7 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.A.reduceFiltration P ((J i).Y X)) (c i • w.coneImpl P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (boxSum s fun i => c i • w.A.reduceFiltration P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

theorem PairMemDomUpperData.mulEqSpan {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, MeasurableCondition sc.n (a i))
    (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hc : ∀ i ∈ s, c i ≤ 1)
    (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ sc.e)
    (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 10 ^ 5 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (prodMulDistribHprod : 10 * sc.Y ^ sc.n ≤ sc.τ * q) (hq : Real.log q ≤ sc.T) :
    ∃ J' : w.AtTopMeasureCondition sc q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = boxSum s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hEPos := sc.valuePos
  have hEBound := sc.addLeLog
  have hValueNonneg_68 := sc.hPowBound
  have inlInr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0Impl : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hEBound.trans (by rw [div_le_one hT0Impl]; linarith)
  have hOneBound_35 : e₀ ≤ 1 := by nlinarith
  have hG0Impl : 0 < sc.G := by linarith
  have cardInProof_125 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have hMulBound_25 : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have : (N : ℝ) * G₀ * 1 ≤ N * G₀ * (N * sc.T) := mul_le_mul_of_nonneg_left cardInProof_125 (by nlinarith)
    nlinarith
  set S := (N : ℝ) * (G₀ + 2) with hSdef
  have hS0 : 0 < S := by rw [hSdef]; nlinarith
  have frameInProof_2 : S ≤ 3 * N * G₀ := by rw [hSdef]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith))
  have hLogBound_38 : Real.log N ≤ sc.T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have differentiableOnEqExp : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h6Impl : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have hDivPosIdentity_5 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h6Impl
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) hDivPosIdentity_5.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + sc.T + sc.T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * sc.T := by linarith
  have hmid : 2000 * N * S * Real.log (2 * S / e₀) ≤ 2000 * N * (3 * N * G₀) * (3 * sc.T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left frameInProof_2 (by positivity)) differentiableOnEqExp hLogNonneg (by nlinarith)
  have hH : (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) ≤ sc.G := by nlinarith
  have hPowEqLeRfl : 2 * S ≤ sc.G := by nlinarith
  have hΛ : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ hValueNonneg_68
    have hN2 : (N : ℝ) ^ 2 ≤ sc.G := by nlinarith
    have hPowBound_4 : (N : ℝ) ^ 3 ≤ sc.G ^ 2 := by
      calc (N : ℝ) ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ inlInr (by norm_num)
        _ = (N ^ 2) ^ 2 := by ring
        _ ≤ sc.G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have hSLeSubmoduleCompletion : S ≤ sc.G := by linarith
    have realInProof_46 : 0 ≤ (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) := by positivity
    have hnum : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G ^ 4 := by
      calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G * sc.G ^ 2 * sc.G := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSLeSubmoduleCompletion (by norm_num)) hPowBound_4 (by positivity)
              (by positivity)) hH realInProof_46 (by positivity)
        _ = 8 * sc.G ^ 4 := by ring
    have hExpIdentity_2 : 0 < (sc.e / 2) ^ 3 := by positivity
    calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤
          8 * sc.G ^ 4 / (sc.e / 2) ^ 3 := div_le_div_of_nonneg_right hnum hExpIdentity_2.le
      _ = 64 * (sc.G / sc.e) ^ 3 * sc.G := by field_simp; ring
      _ ≤ 64 * (sc.G / sc.e) ^ 3 * (sc.G / sc.e) :=
          mul_le_mul_of_nonneg_left (le_div_self hG0Impl.le hEPos he1)
            (mul_nonneg (by norm_num) (pow_nonneg (div_pos hG0Impl hEPos).le 3))
      _ = 64 * (sc.G / sc.e) ^ 4 := by ring
      _ ≤ (sc.G / sc.e) ^ 16 * (sc.G / sc.e) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos hG0Impl hEPos).le 4)
          have hr : (100 : ℝ) ≤ sc.G / sc.e := by linarith [le_div_self hG0Impl.le hEPos he1]
          calc (64 : ℝ) ≤ sc.G / sc.e := by linarith
            _ ≤ (sc.G / sc.e) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (sc.G / sc.e) ^ 20 := by ring
  obtain ⟨J', hJ'⟩ := w.logEqSpan s hs hN a c J hε₀ ha hc hG₀ (by linarith) he₀ hOneBound_35 (half_pos hEPos) hSdef hΛ
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := J'.mono (w := w) (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    hPowEqLeRfl hH (by linarith) le_rfl (by linarith)
  have hfunImpl : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toNeZeroSubmoduleZModDigitsData := labOfApply, of_applyInProof := ?_, le_one := hle, supp := ?_, hat := prodMulDistribHprod, hCardBound := hq }, fun X => ?_⟩
  · rw [hfunImpl]
    exact measurableConditionSum _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul hNeInProof)
  · show labOfApply.Y X = _
    rw [hMatrixConditionGt]
    exact hJ' X

theorem PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.totalDegreeInProof {ω : TotalDegreeRegularCondition} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition 1 a)
    {R B e τ ε : ℝ} (J : w.NeZeroSubmoduleZModDigitsData ω q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, mean := J.mean, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
  have hE1 : IsUniformLocal (lowDigits (P : ℕ) 1 ∘ E) := hE.1.comp (polynomialIdentityZMod (p := (P : ℕ)) hn)
  have hred : ∀ ω', E ω' = submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm X) ω' → (lowDigits (P : ℕ) 1 ∘ E) ω' = submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm X) ω' := by
    intro ω' h
    simp only [Function.comp_apply, h, submoduleInProof_2, lowDigits]
    rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow (P : ℕ) hn)]
  have hpr : eventProbability (fun ω' => (lowDigits (P : ℕ) 1 ∘ E) ω' ≠ submoduleInProof_2 ((P : ℕ) ^ 1) (lieLeNorm X) ω') ≤
      eventProbability (fun ω' => E ω' ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm X) ω') :=
    MeasureTheory.measureReal_mono (fun ω' h h' => h (hred ω' h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.coneImpl P n a E = w.coneImpl P 1 a (lowDigits (P : ℕ) 1 ∘ E) := by
    unfold PairMemDomUpperData.coneImpl
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.submoduleMatrixEqSpanRange (w.sys P h7) ha hn hE.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  exact hP _ ⟨hE1, hpr.trans hE.2⟩

end ZeroFreeHalfPlane
