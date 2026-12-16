module

public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.CastHomApplyNatCastValTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem existsEqvTop {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : MeasurableCondition j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.NeZeroSubmoduleZModDigitsData ω β q j a R B e τ ε) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, topInProof_2 := J.topInProof_2, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have hJImpl := J.names X hX
  unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NameSpanChartKindData at hJImpl ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hJImpl le_rfl fun P _ hP E hE => ?_
  have hEImpl : IsUniformLocal E ∧ eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))) ≤ τ := hE
  have hE1 : IsUniformLocal (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) j ∘ E) := hEImpl.1.comp (polynomialIdentityZMod (p := (P : ℕ)) hjn)
  have hred : ∀ o, E o = w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) →
      (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) j ∘ E) o = w.fractionRingAlgebraMap P j (lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, ArithmeticProofFramework.ResidueGeometry.lowDigits]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.submoduleAddSubmonoid
    · rw [← w.zModIdentity_19 hP' hjn, ZMod.castHom_apply]
    · simp [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.fractionRingAlgebraMap, hP']
  have hpr : eventProbability (fun o => (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) j ∘ E) o ≠ w.fractionRingAlgebraMap P j (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))) ≤
      eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (hred o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.derivationInProof.coneImpl P n a E = w.derivationInProof.coneImpl P j a (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) j ∘ E) := by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.submoduleMatrixEqSpanRange (w.derivationInProof.sys P h7) ha hjn hEImpl.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.DigitsCondition P j τ (ArithmeticProofFramework.ResidueGeometry.lowDigits (P : ℕ) j ∘ E) (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) :=
    ⟨hE1, hpr.trans hEImpl.2⟩
  exact hP _ hH

theorem castIdentity_6 {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.NeZeroSubmoduleZModDigitsData ω β q n a R B e τ ε) :
    (h ▸ J : w.NeZeroSubmoduleZModDigitsData ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem existsAlgebraMapLog {ω : TotalDegreeRegularCondition} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.NeZeroSubmoduleZModDigitsData ω β q n b R B e τ ε) (hb : MeasurableCondition n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.subalgebraInProof ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.algebraMapInProof * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.NeZeroSubmoduleZModDigitsData ω β q n (κ • b) (2 * (R + 2)) (B + w.algebraMapInProof * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.logEqSpan (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w (R' := 2 * (R + 2))
    (B' := B + w.algebraMapInProof * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨labOfApply, fun X => ?_⟩
  rw [hMatrixConditionGt, castIdentity_6 w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [ArithmeticProofFramework.RadialMetricAction.boxEqTop]

theorem approxEqZero {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.IsHomogeneousSubalgebraCondition (0 : w.W.M.F) R B e := by
  have hr : StepCondition (0 : w.W.M.F) 0 := ⟨(unfoldKey one_pos).2.1, (unfoldKey one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).shiftByNegFirstMoment, (Ext.IsRat.isMaximalIffAlgebraMap (IntegralNonposBasicTheory.evalEqZero_20 _) hr).mono ?_ ?_, ?_⟩
  · simp [L2Filtration.valueEqZero_6]; linarith
  · rw [IntegralNonposBasicTheory.valueEqZero_65]; linarith
  · have hENNRealGt : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
    rw [TranscendentalAevalCondition.distIdentity_7 hENNRealGt, L2Filtration.valueEqZero_6, abs_zero];   exact he

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.CastHomApplyNatCastValTheory
