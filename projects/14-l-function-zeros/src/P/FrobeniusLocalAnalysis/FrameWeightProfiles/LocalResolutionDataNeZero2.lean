module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ZModTop
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleMatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem matrixIdentity_1351 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  simp only [conePairing, dist_comm]
  ring

private theorem cardBound_244 (E : LocalResolutionData L) (hE : E.SubringLamCondition 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [LocalResolutionData.top]
  rw [htop, Real.log_pow]
  have hLogLeS : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos hZ0).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hPowEqPowMul_3 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ hZ1 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (hLogLeS.trans hCardEqBy_3) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hPowEqPowMul_3) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg hZ0.le (by linarith [E.hZBound] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem localResolutionDataNeZero_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (Ê : ν → MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : MixedSampleSpace → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → E.LocalResolutionDataCondition X → IsUniformLocal (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, eventProbability (fun ω => Ê i ω ≠ E.finrankBound r (X i) ω) ≤ E.sc.τ / 8) → E.valuationPrimes z → radius z ≤ E.Z ^ κ → IsFixedByStabilizer V z →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, primeCondition_23⟩ := finrankBoundBound (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := PiCongrLeftOptionSubtypeNeTheory.submoduleMatrixLePow_3 (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr hSubalgebraIdentity_5 evalInProof_33 hPosIdentity hX hHX hagreeImpl hz hznImpl hzV
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity_49 : E.SubringLamCondition 7 := hE.mono (le_max_right _ _)
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have hRLePow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ hZ1 (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨elimInProof_4, hElim_8, hres⟩ := ModModDivLtIffLtMulTheory.expIdentityIdentity_4 E r hRLePow Ê V hHX
  have hTopEqLeTrans : ∀ i, q i ≤ E.top := fun i => by
    rcases (hPosIdentity i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have hTopIdentity_50 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r E.top := fun i =>
    ⟨(hPosIdentity i).1.trans (by exact_mod_cast hTopEqLeTrans i), (hPosIdentity i).2.1.trans (hTopEqLeTrans i), Or.inr rfl⟩
  have hTopIdentity_40 : ∀ i, E.MatrixPosCardBitsData m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hSubalgebraIdentity_5 i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast hTopEqLeTrans i), cardBound_244 E hMonoIdentity_49⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.instNeZeroTop
  have hXs : E.LocalResolutionDataCondition (q := fun _ : ν => E.top) elimInProof_4 := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω i => elimInProof_4 i ω) (E' := V) hElim_8
  have hagree' : ∀ i, eventProbability (fun o => E.finrankBound r (X i) o ≠ E.finrankBound r (elimInProof_4 i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.finrankBound r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.finrankBound r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact hagreeImpl i
  have hdist := primeCondition_23 E hCoeffMemExpBound m r a q (fun _ => E.top) X elimInProof_4 hν hSubalgebraIdentity_5 hTopIdentity_40 evalInProof_33 hPosIdentity hTopIdentity_50 hX hXs hagree'
  have hDistGtToNNReal := hST E monicInProof_35 m a (fun _ => E.top) elimInProof_4 V z hν hTopIdentity_40 hElim_8 hz hzV
  have hlip := matrixLeDist_2 (E.S.polynomialIdentity z) (E.S.polynomialIdentity (E.spanUniv a q X))
    (E.S.polynomialIdentity (E.spanUniv a (fun _ => E.top) elimInProof_4))
  have sqrtLog_7 : radius (E.S.polynomialIdentity z) = radius z := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZ0.ne'), one_mul]
  have hErrBound : radius (E.S.polynomialIdentity z) * dist (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv a (fun _ => E.top) elimInProof_4)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [sqrtLog_7, ← hκ]
    exact mul_le_mul hznImpl hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]
      linarith [E.hZBound]
    nlinarith
  rw [matrixIdentity_1351] at hDistGtToNNReal ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end ArtinLSeries.LocalResolutionData

end
