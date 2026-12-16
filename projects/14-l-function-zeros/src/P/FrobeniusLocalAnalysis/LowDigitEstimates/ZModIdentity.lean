module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataIdealInclusion2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem matrixIdentity_990 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : conePairing x y = conePairing y x := by
  simp only [conePairing, dist_comm]
  ring

private theorem ltOfLtOfLeLeTrans (E : LocalResolutionData L) {m n s : ℕ} {G : ℕ → MvPolynomialSubringCondition L} (hG : E.SubmoduleLenCondition m n G)
    (hs : s ≤ n) : E.MvPolynomialReflMoveIntegerCases m s (G s) := by
  obtain ⟨h0, hstepImpl, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => hstepImpl i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem powBoundInProof_1817 {Z : ℝ} (hZImpl : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZ0.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZ0]
    exact hZImpl
  nlinarith

theorem zModIdentity_15 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → UltrafilterTendstoTendstoCharZero E m r₁ r₂ F F' → primeAlgebraicNumbers E m r₁ r₂ t q → primeAlgebraicNumbers E m r₁ r₂ t q' →
      E.LocalResolutionDataCondition X →
      ∃ X' : ∀ z, MixedSampleSpace → expIdentity E.w.D (q' z), E.LocalResolutionDataCondition X' ∧ E.matrixPolynomialIdentity F F' t q X ≤ E.matrixPolynomialIdentity F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, primeCondition_23⟩ := LocalResolutionData.finrankBoundBound (L := L) κ (k + κ + 2)
  obtain ⟨c₂, injectiveAlgebraMap_27⟩ := LocalResolutionData.localResolutionDataIdealInclusion (L := L) hH k'
  obtain ⟨c₃, hN⟩ := LocalResolutionData.powBoundInProof_42 (L := L) κ
  obtain ⟨c₄, hFactorialBound⟩ := HSLetITheory.expIdentityBound_6 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, realInProof_34, hmn, realInProof_42, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, hqA⟩ := hP
  obtain ⟨-, hq', hValuationEqLtOfNotGe⟩ := hP'
  obtain ⟨X', hX', hagImpl⟩ := hFactorialBound E hMonoIdentity_4 m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have flagInProof : ∀ {n s : ℕ} {G : ℕ → MvPolynomialSubringCondition L}, E.SubmoduleLenCondition m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.NeZeroSubmoduleCondition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.idealInclusion (G s)) := by
    intro n s G hG hs hn
    have hsZ : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) realInProof_42
    exact LocalResolutionData.NeZeroSubmoduleCondition.mono le_rfl (hs.trans hn) le_rfl
      (injectiveAlgebraMap_27 E monicInProof_35 m s (G s) hm1 realInProof_34 hmn hsZ (ltOfLtOfLeLeTrans E hG hs))
  have elimSym_2 : ∀ {n s p : ℕ} {G : ℕ → MvPolynomialSubringCondition L}, E.SubmoduleLenCondition m n G → s ≤ n → IntegralIdentityLogCondition E.w E.sc m p →
      E.MatrixPosCardBitsData m (E.idealInclusion (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, realInProof_34, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (ltOfLtOfLeLeTrans E hG hs), hA⟩
  have hdA := primeCondition_23 E hCoeffMemExpBound m (r₁ + r₂) (fun z => E.idealInclusion (F (t z).1)) q q' X X' hι
    (fun z => elimSym_2 hF (ht z).1 (hqA z)) (fun z => elimSym_2 hF (ht z).1 (hValuationEqLtOfNotGe z))
    (fun z => flagInProof hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' hagImpl
  have hdB := primeCondition_23 E hCoeffMemExpBound m (r₁ + r₂) (fun z => E.idealInclusion (F' (t z).2)) q q' X X' hι
    (fun z => elimSym_2 hF' (ht z).2 (hqA z)) (fun z => elimSym_2 hF' (ht z).2 (hValuationEqLtOfNotGe z))
    (fun z => flagInProof hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' hagImpl
  have hXLeExp : ∀ z, IsUniformLocal (X z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).1 hX).1 z
  have hCircleMapIdentity_3 : ∀ z, IsUniformLocal (X' z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X')).1 hX').1 z
  have hnA : radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S)]
    exact hN E hMonoIdentity m (fun z => E.idealInclusion (F (t z).1)) q X hι (fun z => elimSym_2 hF (ht z).1 (hqA z)) hXLeExp
  have hnB : radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes (S := E.S)]
    exact hN E hMonoIdentity m (fun z => E.idealInclusion (F' (t z).2)) q' X' hι (fun z => elimSym_2 hF' (ht z).2 (hValuationEqLtOfNotGe z)) hCircleMapIdentity_3
  have h1 := matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X'))
  have h2 := matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X')) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q' X'))
  rw [matrixIdentity_990 (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X')) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)), matrixIdentity_990 (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X')) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q' X'))] at h2
  have hZ0 : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
    positivity
  have e1 : radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) * dist (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA hdB dist_nonneg (le_trans (valueNonneg _) hnA)
  have e2 : radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q' X')) * dist (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB hdA dist_nonneg (le_trans (valueNonneg _) hnB)
  have hErrBound := powBoundInProof_1817 (le_trans (by norm_num) E.hZBound) κ k
  unfold LocalResolutionData.matrixPolynomialIdentity
  have h1Impl := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
