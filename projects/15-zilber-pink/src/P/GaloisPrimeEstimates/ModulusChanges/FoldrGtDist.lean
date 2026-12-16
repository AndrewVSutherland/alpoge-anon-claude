module
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.FoldrLeAdd
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ModulusChanges.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.NestShrinkNestData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem distBound_94 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
    push_cast
    linarith

theorem foldrGtDist {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).firstMoment = 0) (hx : ∀ i ∈ l, w.IsHomogeneousSubalgebraCondition (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hOneBound_35 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.IsHomogeneousSubalgebraCondition ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.EvalGtNcardCondition e₁ fun P => dist (w.polynomialIdentity P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.polynomialIdentity P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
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
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.RangeStepCondition y ∧ StepLogCondition y e₀ (R₀ + 2 * e₀) ∧ w.heightImpl y ≤ B₀ ∧
      |y.firstMoment| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.heightLeDist (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg hNpos.le he₀.le
  obtain ⟨submoduleZMod_11, divisorsImageInr, IdealBindTheory, hSubmoduleZModDetLaw_2, -, hSubmoduleZModDetLaw⟩ := w.foldrLeAdd ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ hToList hR₁ realInProof_33 hK rfl (le_of_eq (by rw [hPInProof_3, hMEqAdd]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have setoidInProof_19 : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    distBound_94 z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).shiftByNegFirstMoment, ?_, ?_⟩, ?_⟩
  · have hr : StepCondition ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold StepLogCondition at divisorsImageInr
      unfold StepCondition
      exact ⟨divisorsImageInr.2.1, divisorsImageInr.2.2⟩
    refine (Ext.IsRat.isMaximalIffAlgebraMap submoduleZMod_11 hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) realInProof_33
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := IdealBindTheory
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [hPInProof_3, hMEqAdd]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).shiftByNegFirstMoment ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ setoidInProof_19
          have hENNRealGt : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
          rw [TranscendentalAevalCondition.distIdentity_7 hENNRealGt]
          exact hSubmoduleZModDetLaw_2
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have hNNRealEqBy : √(8 * S * K) = e₁ / N := by
      rw [hLogIdentity_4, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', hNpos.ne']]
      exact Real.sqrt_sq (div_pos he₁ hNpos).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have hSmoothHypersurfacesEqIdx : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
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
    have h1 : dist (w.polynomialIdentity P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.polynomialIdentity P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.distBound_24 P _ _).trans ?_
      rw [dist_comm]
      exact setoidInProof_19
    have h3 : dist ((l.map fun i => w.polynomialIdentity P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.polynomialIdentity P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      distBound_94 (fun i => w.polynomialIdentity P (z i)) (fun i => w.polynomialIdentity P (x i)) f (2 * e₀) l
        fun i hi => (w.distBound_24 P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ hNpos).le
        _ = e₁ := by field_simp
    rw [hNNRealEqBy] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.polynomialIdentity P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.polynomialIdentity P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.NestShrinkNestData
