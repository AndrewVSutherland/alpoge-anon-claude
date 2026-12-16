import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition
import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmodulePminCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem sumEqMul_6 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.actNatAbsEq (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toGaussianGeometry.actFiltration (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem mulIdentity_120 {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') :
    (F.E.sumR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem completionIdentityGoodReduction : SubmoduleConditionCondition_3 := by
  intro _hV hW fibreInProof_2 backInProof_2 hPresheafIdentity_2
  obtain ⟨-, -, -, -, -, -, -, -, -, primesCard, -, -, filterLeDivIff, filterPrimes_3, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2Impl, elimNode⟩ := hok
  obtain ⟨evalInProof_2, hEvalCompletionIdentity_2, hEvalCompletionIdentity, completionIdentity⟩ := S.hA.goodReduction F.E
  have hCardLeR : (F.E.sumR : ℝ) = k * ρ := mulIdentity_120 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, evalInProof_2 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.supportLeUniv S := by
    intro t
    refine (hEvalCompletionIdentity t).trans (le_of_eq ?_)
    rw [hCardLeR, sumEqMul_6 d F, F.diteEqLeftConstEq]
    unfold BaseRedAlgebraMapOnFunData.supportLeUniv
    ring
  have m1 := filterLeDivIff S evalInProof_2 (2 * ((k : ℝ) * ρ) * F.supportLeUniv S) S.η hEvalCompletionIdentity_2 S.hValuePos_2 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2Impl) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have differentiableOnEqExp : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have aevalInProof_81 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul aevalInProof_81 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4Impl := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have prodEqMul := filterPrimes_3 S s.2 T hs2Impl (by push_cast; exact hb2)
  have maxLeMaxRightMap := primesCard S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => filterPrimes_3 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1Impl, c1, h1⟩ := m1
  obtain ⟨B2Impl, c2, h2⟩ := prodEqMul
  obtain ⟨MatrixDetCondition, c3Impl, h3⟩ := maxLeMaxRightMap
  refine ⟨B1Impl ∪ B2Impl ∪ MatrixDetCondition, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1Impl ∪ B2Impl) MatrixDetCondition
    have primrecGtUnpair := Finset.card_union_le B1Impl B2Impl
    have hc : ((B1Impl ∪ B2Impl ∪ MatrixDetCondition).card : ℝ) ≤ B1Impl.card + B2Impl.card + MatrixDetCondition.card := by
      have : (B1Impl ∪ B2Impl ∪ MatrixDetCondition).card ≤ B1Impl.card + B2Impl.card + MatrixDetCondition.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3Impl
    calc ((B1Impl ∪ B2Impl ∪ MatrixDetCondition).card : ℝ) ≤ B1Impl.card + B2Impl.card + MatrixDetCondition.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.supportLeUniv S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, frameInProof_3⟩ := hB
    have q1Impl : evalInProof_2 P ≤ S.η := h1 P hP hB1
    obtain ⟨q2Impl, -⟩ := h2 P hP hB2
    have q3Impl := h3 P hP frameInProof_3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => q2Impl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3Impl v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1Impl, b2Impl⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have isOpenMemTarget := PrimesMassTheory.distRes F.E F.existsIsUnitFactorial P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((completionIdentity P E' red).2 s off).trans (by
        rw [hCardLeR]
        exact mul_le_mul_of_nonneg_left q1Impl (by positivity))) hinj hP2 hP1
    exact ⟨q2Impl, hinj, hP1, Real.le_sqrt_of_sq_le isOpenMemTarget⟩

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmodulePminCondition
