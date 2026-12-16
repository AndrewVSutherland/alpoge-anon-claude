import P.AbcPolynomialMethod.AbcNullCertificates.PrimeSubfieldCondition

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

theorem addIdentity_978 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => ω₁ l + ω₂ l) a = asIdealEqP p ω₁ a + asIdealEqP p ω₂ a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem valueNonneg_392 {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ valuationLtOne_2 T l := by
  unfold valuationLtOne_2; split_ifs <;> norm_num

theorem arithmeticLe_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : idealMvPowerSeries K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ submoduleDep p dep K ω γ) {a : ProjectiveVarietiesCondition dep} (ha : a ∈ Q.support) : asIdealEqP p ω a ≤ γ := h ha

theorem addBound_570 (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem arithmeticLe : PrimeSubfieldCondition_35 := by
  intro p _ r s l m Pt hr hl h1 h2 h3 h4 h5
  constructor
  · rw [depIffSupport]
    intro a ha
    have e1 := arithmeticLe_2 h1 ha
    have e2 := arithmeticLe_2 h2 ha
    have e3Impl := arithmeticLe_2 h3 ha
    have e4 := arithmeticLe_2 h4 ha
    have e5 := arithmeticLe_2 h5 ha
    have hw : ∀ y : LtImpl r, (1 : LtImpl r → ℝ) y ≤
        valuationLtOne_2 {LtImpl.aevalEqCoeff} y + valuationLtOne_2 {LtImpl.b0Impl} y + valuationLtOne_2 {LtImpl.coeffGt} y + valuationLtOne_2 {LtImpl.eighthPowerDifference} y +
          valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ) y := by
      intro y
      have n1 := valueNonneg_392 ({LtImpl.aevalEqCoeff} : Finset (LtImpl r)) y
      have n2Impl := valueNonneg_392 ({LtImpl.b0Impl} : Finset (LtImpl r)) y
      have toNNRealSubmodule := valueNonneg_392 ({LtImpl.coeffGt} : Finset (LtImpl r)) y
      have powBoundInProof_3 := valueNonneg_392 ({LtImpl.eighthPowerDifference} : Finset (LtImpl r)) y
      have addLePow := valueNonneg_392 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ : Finset (LtImpl r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference} : Finset (LtImpl r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : valuationLtOne_2 ({LtImpl.aevalEqCoeff} : Finset (LtImpl r)) LtImpl.aevalEqCoeff = 1 := by simp [valuationLtOne_2]
          linarith
        · have : valuationLtOne_2 ({LtImpl.b0Impl} : Finset (LtImpl r)) LtImpl.b0Impl = 1 := by simp [valuationLtOne_2]
          linarith
        · have : valuationLtOne_2 ({LtImpl.coeffGt} : Finset (LtImpl r)) LtImpl.coeffGt = 1 := by simp [valuationLtOne_2]
          linarith
        · have : valuationLtOne_2 ({LtImpl.eighthPowerDifference} : Finset (LtImpl r)) LtImpl.eighthPowerDifference = 1 := by simp [valuationLtOne_2]
          linarith
      · have : valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ : Finset (LtImpl r)) y = 1 := by
          unfold valuationLtOne_2; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := supportIdentitySumLeSumLe (p := p) hw a
    rw [addIdentity_978, addIdentity_978, addIdentity_978, addIdentity_978] at hm
    have hA := addBound_570 r s l (submoduleInProof_26 m) hr hl
    have hA' : ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * submoduleInProof_26 m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [depIffSupport]
    intro a ha
    have e1 := arithmeticLe_2 h1 ha
    have e2 := arithmeticLe_2 h2 ha
    have hw : ∀ y : LtImpl r, valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) y ≤ valuationLtOne_2 {LtImpl.aevalEqCoeff} y + valuationLtOne_2 {LtImpl.b0Impl} y := by
      intro y
      have n1 := valueNonneg_392 ({LtImpl.aevalEqCoeff} : Finset (LtImpl r)) y
      have n2Impl := valueNonneg_392 ({LtImpl.b0Impl} : Finset (LtImpl r)) y
      by_cases hy : y ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : valuationLtOne_2 ({LtImpl.aevalEqCoeff} : Finset (LtImpl r)) LtImpl.aevalEqCoeff = 1 := by simp [valuationLtOne_2]
          have : valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) LtImpl.aevalEqCoeff = 1 := by simp [valuationLtOne_2]
          linarith
        · have : valuationLtOne_2 ({LtImpl.b0Impl} : Finset (LtImpl r)) LtImpl.b0Impl = 1 := by simp [valuationLtOne_2]
          have : valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) LtImpl.b0Impl = 1 := by simp [valuationLtOne_2]
          linarith
      · have : valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl} : Finset (LtImpl r)) y = 0 := by
          unfold valuationLtOne_2; rw [if_neg hy]
        linarith
    have hm := supportIdentitySumLeSumLe (p := p) hw a
    rw [addIdentity_978] at hm
    have hA' : ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) = ((2 * submoduleInProof_26 m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end Arithmetic.A
