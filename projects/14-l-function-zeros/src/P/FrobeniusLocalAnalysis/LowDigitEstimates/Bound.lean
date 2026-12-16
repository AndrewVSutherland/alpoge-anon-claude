module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ElimLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AbsNonposIffUnivEqEmptyTheory

theorem ltOfLtOfLeLeTrans (E : LocalResolutionData L) {m r i : ℕ} {G : ℕ → MvPolynomialSubringCondition L} (hG : E.SubmoduleLenCondition m r G) (hi : i ≤ r) :
    E.MvPolynomialReflMoveIntegerCases m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem idealInclusion_7 (E : LocalResolutionData L) {m r i q : ℕ} {G : ℕ → MvPolynomialSubringCondition L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (realInProof_34 : (m : ℝ) ≤ E.Z) (hG : E.SubmoduleLenCondition m r G) (hi : i ≤ r) (hq : IntegralIdentityLogCondition E.w E.sc m q) :
    E.MatrixPosCardBitsData m (E.idealInclusion (G i)) q :=
  ⟨hm, hmn, realInProof_34, NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (ltOfLtOfLeLeTrans E hG hi), hq⟩

end AbsNonposIffUnivEqEmptyTheory

theorem bound (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L), UltrafilterTendstoTendstoCharZero E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → primeAlgebraicNumbers E m r₁ r₂ t q → E.LocalResolutionDataCondition X →
        E.matrixPolynomialIdentity F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := NeZeroMeasureTheoryTheory.elimLeCard (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have hLeRflIdentity_7 : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F (t z).1)) (q z) := fun z =>
    AbsNonposIffUnivEqEmptyTheory.idealInclusion_7 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have hHS : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F' (t z).2)) (q z) := fun z =>
    AbsNonposIffUnivEqEmptyTheory.idealInclusion_7 E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.idealInclusion (F (t z).1)) q X hLeRflIdentity_7 hX
  have h2 := hc E hE m (fun z => E.idealInclusion (F' (t z).2)) q X hHS hX
  have hPowEqPowAdd : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold LocalResolutionData.matrixPolynomialIdentity
  calc conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X))
        (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X))
      ≤ |conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X))
          (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) *
          radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) := matrixLeMul _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold radius; exact dist_nonneg) (mul_nonneg hPowEqPowAdd (abs_nonneg _))

theorem valueEqZero_472 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → MvPolynomialSubringCondition L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) :
    E.matrixPolynomialIdentity F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → MeasurableBddAboveCarrier L, radius (E.S.polynomialIdentity (E.spanUniv a q X)) = 0 := fun a => by
    rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes]
    simp [LocalResolutionData.spanUniv, hu, boxSum, radius]
  unfold LocalResolutionData.matrixPolynomialIdentity
  have h := matrixLeMul (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X))
    (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
