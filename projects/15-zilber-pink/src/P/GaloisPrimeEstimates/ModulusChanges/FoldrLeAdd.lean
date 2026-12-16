module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ModulusChanges.LogBound
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.GaloisPrimeEstimates.ScaleParameters.FoldrLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem resEqZero (P : Nat.Primes) : w.polynomialIdentity P 0 = 0 :=
  w.polynomialIdentityEqZero P

theorem valueNonnegFin {x : w.W.M.F} {R B e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.IsHomogeneousSubalgebraCondition (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (IntegralNonposBasicTheory.heightNonneg _ hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, IntegralNonposBasicTheory.mono (IntegralNonposBasicTheory.smul hy c) (mul_le_of_le_one_left hR hc')
    (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem foldrLeAdd {ι : Type} (ω : TotalDegreeRegularCondition) (hω : w.subalgebraInProof ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (hSBound_5 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.algebraMapInProof * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.RangeStepCondition (z i) ∧ StepLogCondition (z i) δ R₁ ∧ w.heightImpl (z i) ≤ B₀ ∧ |(z i).firstMoment| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.RangeStepCondition ((l.map z).foldr (· ⊞₂ ·) 0) ∧ StepLogCondition ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.heightImpl ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).firstMoment| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.EvalGtNcardCondition (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.polynomialIdentity P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.polynomialIdentity P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨IntegralNonposBasicTheory.evalEqZero_20 _, unfoldKey hδ, le_of_eq (IntegralNonposBasicTheory.valueEqZero_65 _), by simp [valueEqZero_162],
      (dist_self _).le, ω.arithmeticInProof_4 fun P _ => by simp [w.resEqZero]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨subringInProof_8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, hSubringMemConsSelf, totalDegreeEqElim⟩ := hz i List.mem_cons_self
    obtain ⟨submoduleZMod_11, divisorsImageInr, IdealBindTheory, hSubmoduleZModDetLaw_2, detLaw, hSubmoduleZModDetLaw⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hFoldr : R₁ ≤ S := by nlinarith
    have hkS : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 < S := hδ.trans_le hSBound_5
    have hB₀ : 0 ≤ B₀ := (IntegralNonposBasicTheory.heightNonneg _ subringInProof_8).trans SizedSubringUnivDescPochhammerClass
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (mul_nonneg ?_ hS0.le) (Real.log_nonneg ?_)
      · exact (Nat.cast_nonneg _).trans w.cardLeAlgebraMap
      · rw [le_div_iff₀ hδ]
        linarith
    obtain ⟨hD, hcol, hred⟩ :=
      w.logBound_41 hδ hSBound_5 subringInProof_8 submoduleZMod_11 (unfoldTopUnique idealMvPolynomial hFoldr) (unfoldTopUnique divisorsImageInr hkS)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨IntegralNonposBasicTheory.piFiniteIccLe _ subringInProof_8 submoduleZMod_11, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact StepLogCondition.box hδ idealMvPolynomial divisorsImageInr
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [L2Filtration.addIdentity]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add hSubringMemConsSelf hSubmoduleZModDetLaw_2)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans (add_le_add totalDegreeEqElim detLaw)
    · have hB : ∀ T : Finset (valuationSubringInProof L),
          ∑ q ∈ T, w.resMatrix q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S * w.logCard q ≤ H := by
        intro T
        refine (hcol T).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hf : ∀ q, 0 ≤ w.resMatrix q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S := fun q =>
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * S)).mp ((sq_nonneg _).trans (hred q))
      have hM := w.cardGtPairNode hω (fun q => w.resMatrix q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S) hf hB hK
      refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hSubmoduleZModDetLaw hM) (le_of_eq (by ring)) fun P errInProof_14 hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hSp : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.mpr errInProof_14)
      have h2' := h2 hSp
      have hsq : dist (w.polynomialIdentity P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.polynomialIdentity P (z i) ⊞₂ w.polynomialIdentity P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        simp only [w.polynomialIdentityIffValuation hSp]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ((hred _).trans ?_))
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2'.le this
      have hsh : dist (w.polynomialIdentity P (z i) ⊞₂ w.polynomialIdentity P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.polynomialIdentity P (z i) ⊞₂ (l.map fun j => w.polynomialIdentity P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.polynomialIdentity P (z i) ⊞₂ w.polynomialIdentity P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq hsh
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
