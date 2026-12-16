module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ExponentialGrids.MeasurableIcoIndicator
public import P.GaloisPrimeEstimates.TowerConstants.ExpCardGt
public import P.GaloisPrimeEstimates.TowerConstants.MGeOneLeMulOfOneLeOfOneLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ZeroFreeHalfPlane

variable {g : TendstoFinsetSumCondition}

def expInProof_20 (g : TendstoFinsetSumCondition) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def ExpCondition_13 (A B : DepTauCardDepData g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ expInProof_20 g i ∧ expInProof_20 g (i + 1) ≤ hi)

def leRfl_9 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : DepTauCardDepData g where
  φ := fun _ => 1
  f := f
  hOneBound_4 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def logInProof_30 (g : TendstoFinsetSumCondition) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def ifNeg (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def leRfl_14 (g : TendstoFinsetSumCondition) (n iA tA j : ℕ) : DepTauCardDepData g :=
  if j ≤ n then g.leRfl iA tA else leRfl_9 g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def univInProof (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : DepTauCardDepData g) (j : ℕ) : (L ≃ₐ[ℚ] L) → DepTauCardDepData g :=
  leRfl_2 σ (leRfl_14 g n iA tA j) (leRfl_9 g (ifNeg n iL S.f j))

namespace IcoEqEmptyOfLeSumRangeOneTheory

theorem aEqB_65 {A B : DepTauCardDepData g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [DepTauCardDepData.mk.injEq]
  exact ⟨hφ, hf⟩

theorem unfoldMulLeMulOfNonnegLeftLe (g : TendstoFinsetSumCondition) {i k : ℕ} (h : i ≤ k) : expInProof_20 g i ≤ expInProof_20 g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.hValuePos_2.le)) g.hValuePos.le

theorem expBound_139 (g : TendstoFinsetSumCondition) (i : ℕ) : g.β ≤ expInProof_20 g i :=
  le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le))

theorem leRflIdentity_2 (g : TendstoFinsetSumCondition) (n iA tA j i : ℕ) :
    (leRfl_14 g n iA tA j).f i = if j ≤ n then (if iA ≤ i ∧ i < tA then 1 else 0) else 0 := by
  unfold leRfl_14
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem univEqLeRfl_3 (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : DepTauCardDepData g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (univInProof g σ n iA tA iL S j τ').f i =
      (if τ' = 1 then (leRfl_14 g n iA tA j).f i else 0) + (if τ' = σ then ifNeg n iL S.f j i else 0) :=
  rfl

theorem univIdentity_37 {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA tA iL : ℕ} {S : DepTauCardDepData g} {j i : ℕ} :
    (univInProof g σ n iA tA iL S j σ).f i = ifNeg n iL S.f j i := by
  rw [univEqLeRfl_3, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem univEqLeRfl_2 {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA tA iL : ℕ} {S : DepTauCardDepData g} {j i : ℕ} :
    (univInProof g σ n iA tA iL S j 1).f i = (leRfl_14 g n iA tA j).f i := by
  rw [univEqLeRfl_3, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem univEqZero_4 {g : TendstoFinsetSumCondition} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA tA iL : ℕ}
    {S : DepTauCardDepData g} {j i : ℕ} : (univInProof g σ n iA tA iL S j τ').f i = 0 := by
  rw [univEqLeRfl_3, if_neg h1, if_neg h2, add_zero]

end IcoEqEmptyOfLeSumRangeOneTheory

theorem univEqLeRfl (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : DepTauCardDepData g) :
    univInProof g σ n iA tA iL S 0 = leRfl_2 σ (g.leRfl iA tA) S := by
  funext τ'
  have h1 : leRfl_14 g n iA tA 0 = g.leRfl iA tA := if_pos (Nat.zero_le n)
  have hd : ∀ i, ifNeg n iL S.f 0 i = S.f i := fun i => by
    unfold ifNeg
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine IcoEqEmptyOfLeSumRangeOneTheory.aEqB_65 rfl (funext fun i => ?_)
  rw [IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_3, h1, hd]
  rfl

theorem univEqZero_2 (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : DepTauCardDepData g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (univInProof g σ n iA tA iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : ifNeg n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold ifNeg
    rw [if_neg hn]
    split_ifs <;> omega
  rw [IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_3, IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2, if_neg hn, hd]
  simp

theorem univIdentity_14 (g : TendstoFinsetSumCondition) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : DepTauCardDepData g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → univInProof g σ n iA tA iL S (j + 1) τ' = univInProof g σ n iA tA iL S j τ') ∧
      ExpCondition_13 (univInProof g σ n iA tA iL S j σ) (univInProof g σ n iA tA iL S (j + 1) σ) g.β (expInProof_20 g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => IcoEqEmptyOfLeSumRangeOneTheory.aEqB_65 rfl (funext fun i => ?_), ?_⟩
  · rw [IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_3, IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_3, if_neg hτ', if_neg hτ', IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2,
      IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2, if_pos hj1, if_pos hj2]
  · intro i
    rw [IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ, IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ]
    unfold ifNeg
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun hNeInProof => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨IcoEqEmptyOfLeSumRangeOneTheory.expBound_139 g i, IcoEqEmptyOfLeSumRangeOneTheory.unfoldMulLeMulOfNonnegLeftLe g hi⟩
      · rw [if_neg hi, if_neg hi] at hNeInProof
        exact absurd rfl hNeInProof

theorem univIdentity_15 (g : TendstoFinsetSumCondition) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : DepTauCardDepData g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → univInProof g σ n iA tA iL S (n + 1) τ' = univInProof g σ n iA tA iL S n τ') ∧
      ExpCondition_13 (univInProof g σ n iA tA iL S n 1) (univInProof g σ n iA tA iL S (n + 1) 1) (expInProof_20 g iA) (expInProof_20 g tA) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => IcoEqEmptyOfLeSumRangeOneTheory.aEqB_65 rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ, IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ]
      have := hS i
      unfold ifNeg
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [IcoEqEmptyOfLeSumRangeOneTheory.univEqZero_4 hτ' h2, IcoEqEmptyOfLeSumRangeOneTheory.univEqZero_4 hτ' h2]
  · intro i
    rw [IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_2 hσ, IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_2 hσ, IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2,
      IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun hNeInProof => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < tA
      · exact ⟨IcoEqEmptyOfLeSumRangeOneTheory.unfoldMulLeMulOfNonnegLeftLe g hi.1, IcoEqEmptyOfLeSumRangeOneTheory.unfoldMulLeMulOfNonnegLeftLe g hi.2⟩
      · rw [if_neg hi] at hNeInProof
        exact absurd rfl hNeInProof

theorem univIdentity_19 (g : TendstoFinsetSumCondition) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : DepTauCardDepData g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → univInProof g σ n iA tA iL S (n + 2 + r) τ' = univInProof g σ n iA tA iL S (n + 1 + r) τ') ∧
      ExpCondition_13 (univInProof g σ n iA tA iL S (n + 1 + r) σ) (univInProof g σ n iA tA iL S (n + 2 + r) σ)
        (expInProof_20 g iL) (expInProof_20 g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => IcoEqEmptyOfLeSumRangeOneTheory.aEqB_65 rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_2 hσ, IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_2 hσ, IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2,
        IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2, if_neg h1, if_neg h2]
    · rw [IcoEqEmptyOfLeSumRangeOneTheory.univEqZero_4 h3 hτ', IcoEqEmptyOfLeSumRangeOneTheory.univEqZero_4 h3 hτ']
  · intro i
    rw [IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ, IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ]
    unfold ifNeg
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun hNeInProof => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at hNeInProof
        exact absurd rfl hNeInProof
      · rw [if_neg hi, if_neg hi] at hNeInProof
        have hIABound : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨IcoEqEmptyOfLeSumRangeOneTheory.unfoldMulLeMulOfNonnegLeftLe g (by omega), IcoEqEmptyOfLeSumRangeOneTheory.unfoldMulLeMulOfNonnegLeftLe g hIABound⟩

theorem univEqZero (g : TendstoFinsetSumCondition) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : DepTauCardDepData g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (univInProof g σ n iA tA iL S j σ).f i ≤ n ∧ (univInProof g σ n iA tA iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (univInProof g σ n iA tA iL S j τ').f i = 0 := by
  rw [IcoEqEmptyOfLeSumRangeOneTheory.univIdentity_37 hσ, IcoEqEmptyOfLeSumRangeOneTheory.univEqLeRfl_2 hσ, IcoEqEmptyOfLeSumRangeOneTheory.leRflIdentity_2]
  refine ⟨?_, ?_, fun τ' h1 h2 => IcoEqEmptyOfLeSumRangeOneTheory.univEqZero_4 h1 h2⟩
  · have := hS i
    unfold ifNeg
    split_ifs <;> omega
  · split_ifs <;> omega

theorem expBound_34 (g : TendstoFinsetSumCondition) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * expInProof_20 g iA / P ≤ expInProof_20 g (logInProof_30 g iA P) ∧
      (0 < logInProof_30 g iA P → expInProof_20 g (logInProof_30 g iA P) ≤ 5 * expInProof_20 g iA / P) := by
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have modularGroup : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have hAevalGtElim : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have differentiableOnEqExp : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg differentiableOnEqExp hη.le
  unfold logInProof_30 expInProof_20
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have hk1Impl : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have hk2Impl : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr hk1Impl).trans (Real.exp_log hAevalGtElim).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log hAevalGtElim).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr hk2Impl
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (expBound_25 g).trans (by norm_num)
  have hXPos := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have hBEImpl : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have hZ1 : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ hXPos]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ hXPos]
      linarith [mul_le_mul_of_nonneg_left he hXPos.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left hZ1 hBEImpl
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 hBEImpl
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have hE1 : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left hE1 hβ.le]

def logInProof_33 (g : TendstoFinsetSumCondition) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def icoIndicatorLog (g : TendstoFinsetSumCondition) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.icoIndicator (iA + 1) (logInProof_33 g iA Q)

theorem expStrictBound (g : TendstoFinsetSumCondition) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ rangeIoi_2 1 (icoIndicatorLog g iA Q) ∧ MeasurableCondition 1 (icoIndicatorLog g iA Q) ∧
      (∀ m μ, icoIndicatorLog g iA Q m μ ≤ 1) ∧
      (∀ m μ, icoIndicatorLog g iA Q m μ ≠ 0 → expInProof_20 g (iA + 1) < μ ∧ μ ≤ expInProof_20 g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hAevalGtElim : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have hm2Impl : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : logInProof_33 g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → icoIndicatorLog g iA Q j μ = 0 := fun j μ hj => by
    simp [icoIndicatorLog, TendstoFinsetSumCondition.icoIndicator, hj]
  have hemp : ¬ iA + 1 ≤ logInProof_33 g iA Q → ∀ μ, icoIndicatorLog g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (logInProof_33 g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [icoIndicatorLog, TendstoFinsetSumCondition.icoIndicator, this]
  have hcast : iA + 1 ≤ logInProof_33 g iA Q → ((logInProof_33 g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : logInProof_33 g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have hle1 : ∀ j μ, icoIndicatorLog g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ logInProof_33 g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, icoIndicatorLog, IndicatorUnionOfDisjointIocTheory.icoIndicatorEqIoc g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, icoIndicatorLog g iA Q j μ ≠ 0 → iA + 1 ≤ logInProof_33 g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ logInProof_33 g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((icoIndicatorLog g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [icoIndicatorLog, IndicatorUnionOfDisjointIocTheory.icoIndicatorEqIoc g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : MeasurableCondition 1 (icoIndicatorLog g iA Q) := by
    unfold MeasurableCondition
    refine ⟨fun j => PiCongrLeftMGeTheory.measurableIcoIndicator g _ _ j, ⟨1, hle1⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, hle1, fun j μ h => ?_⟩
  · simp only [rangeIoi_2, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ logInProof_33 g iA Q
    · have hc := hcast hI
      have hLoNonneg_2 : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have hLoLeHi_2 : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η) := IcoEqEmptyOfLeSumRangeOneTheory.unfoldMulLeMulOfNonnegLeftLe g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans hLoNonneg_2 hμ.1
      have hfunImpl : ∀ μ : ℝ, ((icoIndicatorLog g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [icoIndicatorLog, IndicatorUnionOfDisjointIocTheory.icoIndicatorEqIoc g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logInProof_33 g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [hfunImpl]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le hLoLeHi_2, integral_inv_of_pos hLoNonneg_2 (hLoNonneg_2.trans_le hLoLeHi_2),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (logInProof_33 g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (logInProof_33 g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have hMBound : m ≤ 1 := by rw [htop] at hI; omega
      have hltInProof_2 : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast hMBound
        linarith
      have := mul_le_mul_of_nonneg_right hltInProof_2 hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : expInProof_20 g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold expInProof_20
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hAevalGtElim]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (logInProof_33 g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

