module

public import P.ResidueConePoints.TransvectionCones.SubmoduleZMod
public import P.ResidueConePoints.TransvectionCones.ZModGtSubmoduleCondition
public import P.ResidueConePoints.TransvectionCones.KerDefCore
public import P.ResidueConePoints.TransvectionCones.ToFunAevalIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModLeMul_3 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : MeasurableConditionCardCondition ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hValueNonneg_42 : q₃ = q₂ * m) (hbig : ContainsSpecialLinearImpl ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (finiteIndexInProof_34 : MatrixPosCardBitsData ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (hvImpl : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D q₂)
    (U : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D m) (hZU : IsUniformLocal (pairVariables (fun o ν => Z ν o) fun o ν => U ν o))
    (evalFinrankIdentity : FamElimInrDepNilData) (topInProof_63 : evalFinrankIdentity.Is fun o ν => U ν o) (hoff : evalFinrankIdentity.LocSetoidCondition fun o ν => Z ν o) (ϱ : ℝ≥0)
    (realInProof_91 : (ϱ : ℝ) ≤ S) (hLamBound_3 : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      ZeroFreeHalfPlane.SubmoduleCondition_2 (rankLeMinpoly S) E' (fun ν => ArithmeticProofFramework.ResidueGeometry.lieLeNorm (submoduleZMod_71 w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
        w.ScCondition P n (rankLeMinpoly S) E (fun ν => w.submoduleInProof_5 1 (Z ν)) →
        dist (ArtinLSeries.GaloisConjugateShifts.toExtLeMatrix (w.A.res P) evalFinrankIdentity ϱ (w.derivationInProof.lNeCard P n (fun ν => A ν.1 ν.2.1) E'))
          (resInProof_7 w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, hPowBound_83, hnPImpl⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, hAevalEqDerivation, hX, hH⟩ := SubmoduleCondition_2.zModGtSubmoduleCondition hreg hValueNonneg_42 hbig hm finiteIndexInProof_34 v hvImpl Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := FinRangeSuccFinOneEqZeroTheory.distLePow_55 hreg hValueNonneg_42 hPowBound_83 hbig finiteIndexInProof_34 v Z U hZU evalFinrankIdentity topInProof_63 hoff hP F₀ Q hAevalEqDerivation hX A
    (hSt P hP).1 ϱ realInProof_91 (hLamBound_3 P hP) ψ
  have h2 := MatrixInProof.distLePow_33 hreg hcard hbig hP (hnPImpl P hP) Z F₀ Q U hAevalEqDerivation hX v A (hSt P hP).1 ϱ realInProof_91
    (hLamBound_3 P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have e5 : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have hAddEqValuation : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have hPowIdentity_592 : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [e5, hAddEqValuation]
  linarith

end ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory
