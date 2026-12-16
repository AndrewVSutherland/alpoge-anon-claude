module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ModulusChanges.FoldrLeAdd
public import P.GaloisPrimeEstimates.ModulusChanges.LogBound
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.AddMonoidAlgebraCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

private theorem matrixConditionGt_5 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, IsPolarToInvariants (y i)) : IsPolarToInvariants (boxSum s fun i => c i • y i) := by
  show IsPolarToInvariants ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, IsPolarToInvariants (y i)) → IsPolarToInvariants ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.isDense
      exact ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixCondition_3
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.isClosedMatrixCondition w.toSubmoduleMaskElimMaskData.toExt).2.1 _ _ ((Ext.isClosedMatrixCondition w.toSubmoduleMaskElimMaskData.toExt).2.2 _ _ (hl i List.mem_cons_self))
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem spanGtDist {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (c : ι → ℝ≥0) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ s, (x i).firstMoment = 0) (hx : ∀ i ∈ s, w.IsHomogeneousSubalgebraCondition (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hOneBound_35 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.IsHomogeneousSubalgebraCondition (boxSum s fun i => c i • x i) (2 * S) (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))
        (20 * N * e₀) ∧
      ω.EvalGtNcardCondition e₁ fun P => dist (w.polynomialIdentity P (boxSum s fun i => c i • x i)) (boxSum s fun i => c i • w.polynomialIdentity P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀) with hPInProof_3
  set m := w.algebraMapInProof * S * Real.log (2 * S / e₀) with hMEqAdd
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans w.cardLeAlgebraMap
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
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have hH0 : 0 ≤ H := by
    have : (N : ℝ) * m = w.algebraMapInProof * N * S * Real.log (2 * S / e₀) := by rw [hMEqAdd]; ring
    rw [hPInProof_3]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ s → (w.RangeStepCondition y ∧ StepLogCondition y e₀ (R₀ + 2 * e₀) ∧ w.heightImpl y ≤ B₀ ∧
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
  obtain ⟨submoduleZMod_11, divisorsImageInr, IdealBindTheory, hSubmoduleZModDetLaw_2, detLaw, hSubmoduleZModDetLaw⟩ := w.foldrLeAdd ω hω z (fun i => c i • x i) (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ hToList hR₁ realInProof_33 hK rfl (le_of_eq (by rw [hPInProof_3, hMEqAdd]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).shiftByNegFirstMoment, ?_, ?_⟩, ?_⟩
  · have hr : StepCondition ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold StepLogCondition at divisorsImageInr
      unfold StepCondition
      exact ⟨divisorsImageInr.2.1, divisorsImageInr.2.2⟩
    refine (Ext.IsRat.isMaximalIffAlgebraMap submoduleZMod_11 hr).mono ?_ ?_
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
          have hENNRealGt : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
          rw [TranscendentalAevalCondition.distIdentity_7 hENNRealGt]
          exact hSubmoduleZModDetLaw_2
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have hNNRealEqBy : √(8 * S * K) = e₁ / N := by
      rw [hLogIdentity_4, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', hNpos.ne']]
      exact Real.sqrt_sq (div_pos he₁ hNpos).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have hSmoothHypersurfacesEqIdx : (s.toList.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have hMulEqLtOfLtOfLe : 0 < K * ω.Λ := mul_pos hK ω.hValuePos_5
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) hH0) hMulEqLtOfLtOfLe.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ hMulEqLtOfLtOfLe, hLogIdentity_4,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h8Impl]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hSubmoduleZModDetLaw hSmoothHypersurfacesEqIdx fun P _ hP => ?_
    have h1 : dist (w.polynomialIdentity P (boxSum s fun i => c i • x i)) (w.polynomialIdentity P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.distBound_24 P _ _).trans ?_
      rw [dist_comm]
      exact detLaw
    have h3 : dist ((s.toList.map fun i => w.polynomialIdentity P (z i)).foldr (· ⊞₂ ·) 0)
        (boxSum s fun i => c i • w.polynomialIdentity P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (boxSum s fun i => w.polynomialIdentity P (z i)) _ ≤ _
      refine (distBound_7 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.polynomialIdentity P (z i)) (c i • w.polynomialIdentity P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← w.polynomialIdentityEqResidue]
            exact (w.distBound_24 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ hNpos).le
        _ = e₁ := by field_simp
    rw [hNNRealEqBy] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.polynomialIdentity P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.polynomialIdentity P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem logEqSpan {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData ω β q n (a i) R₀ B₀ e₀ τ ε₀) (hω : w.subalgebraInProof ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, MeasurableCondition n (a i)) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (hOneBound_35 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω β q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = boxSum s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have inlInr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : IsUniformLocal X) => w.spanGtDist s hs hN (fun i => (J i).Y X) c ω hω
    (fun i _ => NeZeroSubmoduleZModDigitsData.eNNRealLeBall w (J i) hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ hOneBound_35 he₁ hS hΛ
  refine ⟨{ Y := fun X => boxSum s fun i => c i • (J i).Y X
            eqv := ?_
            topInProof_2 := fun X hX => w.matrixConditionGt_5 s c _ fun i _ => (J i).topInProof_2 X hX
            fix := ?_
            approx := fun X hX => IsHomogeneousSubalgebraCondition.mono w (hsum X hX).1 le_rfl le_rfl (by nlinarith)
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
      (fun i P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) →
        dist (w.polynomialIdentity P ((J i).Y X)) (w.derivationInProof.coneImpl P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    unfold PairMemDomUpperData.NameSpanChartKindData
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hallImpl (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      have hEImpl : IsUniformLocal E ∧ _ := hE
      show dist (w.polynomialIdentity P (boxSum s fun i => c i • (J i).Y X))
        (w.derivationInProof.coneImpl P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.derivationInProof.sumEqY P s a c ha hEImpl.1]
      have h3 : dist (boxSum s fun i => c i • w.polynomialIdentity P ((J i).Y X)) (boxSum s fun i => c i • w.derivationInProof.coneImpl P n (a i) E) ≤
          s.card * e₀ := by
        refine (distBound_7 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.polynomialIdentity P ((J i).Y X)) (c i • w.derivationInProof.coneImpl P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              erw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (boxSum s fun i => c i • w.polynomialIdentity P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

private theorem addLeAlgebraMap_2 {d algebraMapInProof N T G e Λ G₀ e₀ : ℝ} (hd1Impl : 1 ≤ d) (hdc : d ≤ algebraMapInProof) (inlInr : 1 ≤ N)
    (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hEPos : 0 < e) (hEBound : e ≤ 1 / T) (hValueNonneg_68 : (G / e) ^ 20 ≤ Λ) (he₀ : 0 < e₀)
    (hOneBound_35 : e₀ ≤ 1) (hG₀ : 1 ≤ G₀) (logInProof_163 : Real.log (G₀ / e₀) ≤ T) (hN' : N ≤ Real.exp T)
    (hG : 50 * algebraMapInProof * N ^ 2 * T * G₀ ≤ G) :
    2 * (N * (G₀ + 2)) ≤ G ∧
      N * G₀ + algebraMapInProof * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀) ≤ G ∧
      d * (8 * (N * (G₀ + 2)) * N ^ 3 *
        (N * G₀ + algebraMapInProof * N * (N * (G₀ + 2)) * Real.log (2 * (N * (G₀ + 2)) / e₀))) / (e / 2) ^ 3 ≤ Λ := by
  set S := N * (G₀ + 2) with hSdef
  have hOneLeC_2 : (1 : ℝ) ≤ algebraMapInProof := hd1Impl.trans hdc
  have hT0Impl : 0 < T := by linarith
  have he1 : e ≤ 1 := hEBound.trans (by rw [div_le_one hT0Impl]; linarith)
  have hG0Impl : 0 < G := by linarith
  have cardInProof_125 : (1 : ℝ) ≤ N * T := by nlinarith
  have hLeSelfPowIdentity_3 : (1 : ℝ) ≤ T * G₀ := by nlinarith
  have hClosedBallMembership : 0 ≤ algebraMapInProof * N ^ 2 * T * G₀ := by positivity
  have hPowEqBy_284 : N ^ 2 ≤ N ^ 2 * T * G₀ := by
    have : N ^ 2 * 1 ≤ N ^ 2 * (T * G₀) := mul_le_mul_of_nonneg_left hLeSelfPowIdentity_3 (by positivity)
    linarith [show N ^ 2 * (T * G₀) = N ^ 2 * T * G₀ by ring]
  have hAlgebraMapEqBy_28 : N ^ 2 * T * G₀ ≤ algebraMapInProof * N ^ 2 * T * G₀ := by
    have : (0 : ℝ) ≤ N ^ 2 * T * G₀ := by positivity
    nlinarith
  have hMulBound_25 : N * G₀ ≤ N ^ 2 * T * G₀ := by
    have : N * G₀ * 1 ≤ N * G₀ * (N * T) := mul_le_mul_of_nonneg_left cardInProof_125 (by nlinarith)
    nlinarith
  have hS0 : 0 < S := by rw [hSdef]; nlinarith
  have frameInProof_2 : S ≤ 3 * N * G₀ := by rw [hSdef]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by nlinarith))
  have hLogBound_38 : Real.log N ≤ T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have differentiableOnEqExp : Real.log (2 * S / e₀) ≤ 3 * T := by
    have h6Impl : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have hDivPosIdentity_5 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h6Impl
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) hDivPosIdentity_5.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + T + T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * T := by linarith
  have hmid : algebraMapInProof * N * S * Real.log (2 * S / e₀) ≤ algebraMapInProof * N * (3 * N * G₀) * (3 * T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left frameInProof_2 (by positivity)) differentiableOnEqExp hLogNonneg (by positivity)
  have hDistGt : algebraMapInProof * N * (3 * N * G₀) * (3 * T) = 9 * (algebraMapInProof * N ^ 2 * T * G₀) := by ring
  have hH : N * G₀ + algebraMapInProof * N * S * Real.log (2 * S / e₀) ≤ G := by
    linarith [hMulBound_25, hAlgebraMapEqBy_28, hmid, hDistGt, hG, hClosedBallMembership]
  have hPowEqLeRfl : 2 * S ≤ G := by linarith [frameInProof_2, hMulBound_25, hAlgebraMapEqBy_28, hG, hClosedBallMembership]
  refine ⟨hPowEqLeRfl, hH, ?_⟩
  refine le_trans ?_ hValueNonneg_68
  have hN2 : N ^ 2 ≤ G := by linarith [hPowEqBy_284, hAlgebraMapEqBy_28, hG, hClosedBallMembership]
  have hPowBound_4 : N ^ 3 ≤ G ^ 2 := by
    calc N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ inlInr (by norm_num)
      _ = (N ^ 2) ^ 2 := by ring
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
  have hSLeSubmoduleCompletion : S ≤ G := by linarith
  have hDLeCard : d ≤ G := by
    have hN1 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ inlInr
    have hMulEqOneLeMulOfOneLeOfOneLe_5 : (1 : ℝ) ≤ N ^ 2 * T * G₀ := by linarith
    have : algebraMapInProof * 1 ≤ algebraMapInProof * (N ^ 2 * T * G₀) := mul_le_mul_of_nonneg_left hMulEqOneLeMulOfOneLeOfOneLe_5 (by linarith)
    linarith [show algebraMapInProof * (N ^ 2 * T * G₀) = algebraMapInProof * N ^ 2 * T * G₀ by ring]
  have realInProof_46 : 0 ≤ N * G₀ + algebraMapInProof * N * S * Real.log (2 * S / e₀) := by positivity
  have hnum : d * (8 * S * N ^ 3 * (N * G₀ + algebraMapInProof * N * S * Real.log (2 * S / e₀))) ≤ 8 * G ^ 5 := by
    calc d * (8 * S * N ^ 3 * (N * G₀ + algebraMapInProof * N * S * Real.log (2 * S / e₀))) ≤
          G * (8 * G * G ^ 2 * G) := by
          refine mul_le_mul hDLeCard (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSLeSubmoduleCompletion (by norm_num)) hPowBound_4
            (by positivity) (by positivity)) hH realInProof_46 (by positivity)) (by positivity) hG0Impl.le
      _ = 8 * G ^ 5 := by ring
  have hExpIdentity_2 : 0 < (e / 2) ^ 3 := by positivity
  have logSc : G ≤ G / e := le_div_self hG0Impl.le hEPos he1
  calc d * (8 * S * N ^ 3 * (N * G₀ + algebraMapInProof * N * S * Real.log (2 * S / e₀))) / (e / 2) ^ 3 ≤
        8 * G ^ 5 / (e / 2) ^ 3 := div_le_div_of_nonneg_right hnum hExpIdentity_2.le
    _ = 64 * (G / e) ^ 3 * G ^ 2 := by field_simp; ring
    _ ≤ 64 * (G / e) ^ 3 * (G / e) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0Impl.le logSc 2)
          (mul_nonneg (by norm_num) (pow_nonneg (div_pos hG0Impl hEPos).le 3))
    _ = 64 * (G / e) ^ 5 := by ring
    _ ≤ (G / e) ^ 15 * (G / e) ^ 5 := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos hG0Impl hEPos).le 5)
        have hr' : (100 : ℝ) ≤ G / e := by linarith
        calc (64 : ℝ) ≤ G / e := by linarith
          _ ≤ (G / e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    _ = (G / e) ^ 20 := by ring

theorem mulEqSpan {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hω : w.subalgebraInProof sc.ω) (hε₀ : 0 ≤ ε₀)
    (ha : ∀ i ∈ s, MeasurableCondition sc.n (a i)) (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (hc : ∀ i ∈ s, c i ≤ 1) (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀)
    (hε : N * ε₀ + sc.e / 2 ≤ sc.e) (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 50 * w.algebraMapInProof * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (prodMulDistribHprod : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q)
    (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J' : w.AtTopMeasureCondition sc β q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = boxSum s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hEPos := sc.valuePos
  have hEBound := sc.addLeLog
  have inlInr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0Impl : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hEBound.trans (by rw [div_le_one hT0Impl]; linarith)
  have hNe : (N : ℝ) * e₀ ≤ 1 := by linarith
  have hOneBound_35 : e₀ ≤ 1 := by
    have : e₀ ≤ (N : ℝ) * e₀ := le_mul_of_one_le_left he₀.le inlInr
    linarith
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  obtain ⟨hPowEqLeRfl, hH, hΛ⟩ := addLeAlgebraMap_2 hd1Impl w.cardLeAlgebraMap inlInr hT sc.maxBound hEPos hEBound sc.hPowBound he₀ hOneBound_35 hG₀
    logInProof_163 hN' hG
  obtain ⟨J', hJ'⟩ := w.logEqSpan s hs hN a c J hω hε₀ ha hc hG₀ (by linarith) he₀ hOneBound_35 (half_pos hEPos)
    rfl hΛ
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := NeZeroSubmoduleZModDigitsData.mono w J' (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    hPowEqLeRfl hH (by linarith) le_rfl (by linarith)
  have hfunImpl : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toNeZeroSubmoduleZModDigitsData := labOfApply, subalgebraInProof_10 := hω, of_applyInProof := ?_, le_one := hle, supp := ?_, hat := prodMulDistribHprod, hCardBound := hq },
    fun X => ?_⟩
  · rw [hfunImpl]
    exact measurableConditionSum _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul hNeInProof)
  · show labOfApply.Y X = _
    rw [hMatrixConditionGt]
    exact hJ' X

theorem NeZeroSubmoduleZModDigitsData.totalDegreeInProof {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition 1 a)
    {R B e τ ε : ℝ} (J : w.NeZeroSubmoduleZModDigitsData ω β q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, topInProof_2 := J.topInProof_2, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have hJImpl := J.names X hX
  unfold PairMemDomUpperData.NameSpanChartKindData at hJImpl ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hJImpl le_rfl fun P _ hP E hE => ?_
  have hEImpl : IsUniformLocal E ∧ eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))) ≤ τ := hE
  have hE1 : IsUniformLocal (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) 1 ∘ E) := hEImpl.1.comp (polynomialIdentityZMod (p := (P : ℕ)) hn)
  have hred : ∀ o, E o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) →
      (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) 1 ∘ E) o = w.fractionRingAlgebraMap P 1 (lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, ArithmeticProofFramework.ResidueGeometry.lowDigits]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.submoduleAddSubmonoid
    · rw [← w.zModIdentity_19 hP' hn, ZMod.castHom_apply]
    · simp [PairMemDomUpperData.fractionRingAlgebraMap, hP']
  have hpr : eventProbability (fun o => (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) 1 ∘ E) o ≠ w.fractionRingAlgebraMap P 1 (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))) ≤
      eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (hred o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.derivationInProof.coneImpl P n a E = w.derivationInProof.coneImpl P 1 a (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) 1 ∘ E) := by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.submoduleMatrixEqSpanRange (w.derivationInProof.sys P h7) ha hn hEImpl.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.DigitsCondition P 1 τ (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) 1 ∘ E) (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) :=
    ⟨hE1, hpr.trans hEImpl.2⟩
  exact hP _ hH

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
