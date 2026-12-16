module
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard
public import P.GaloisPrimeEstimates.ExponentialGrids.MaxMin
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ExponentialGrids.LogEqZero
public import P.GaloisPrimeEstimates.ExponentialGrids.LogBound
public import P.GaloisPrimeEstimates.ExponentialGrids.RangeLeLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

open IccIndicatorApplyTheory in
theorem logInProof_52 {e : ℝ → ℝ} (he : ContDiffTsupportCondition (1 / 20) e) (g : TendstoFinsetSumCondition) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (hMulLeAdd : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let realInProof_137 : ℝ → ℝ := logInProof_12 e (1 / 20) h₀ β' 0 j₂
    let logInProof_176 : ℝ → ℝ := logInProof_12 e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA tA : ℕ → ℕ),
      (∀ α < A, iA α ≤ tA α ∧ tA α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (tA α * g.η) ∧ g.β * Real.exp (tA α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (matrixEqCard A α (logInProof_176 μ) - g.icoIndicator (iA α) (tA α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), logInProof_176 μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (tA α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (matrixEqCard A (A - 1 - α) (realInProof_137 μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → realInProof_137 μ = 0 := by
  intro h₀ β' j₂ j₃ realInProof_137 logInProof_176
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have hOrderBound : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) hOrderBound
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have hMulIdentity_184 : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have hM0Impl : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have hHIdentity := g.hValuePos
  have hEqInProof_45 := g.hValuePos_2
  have hBoundary := g.hLe_3
  have hExpEqBy_10 : Real.exp g.η ≤ 10 / 9 := expBound_29 (by linarith)
  have hρ := mulLeAdd_13 hh
  have kInProof : (0 : ℝ) ≤ (icc_2 (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have hXLePow : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos hM0Impl hβ')]; field_simp
  have hOneStrictBound_4 : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have hLogEqLtFloorAddOne_2 : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have hLogEqLtFloorAddOne : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at hLogEqLtFloorAddOne_2 hLogEqLtFloorAddOne
  have hlocMon : 15 / 16 ≤ Real.log (M / β') := by
    have expInProof_148 : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) expInProof_148
    linarith
  have lamInProof_78 : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have h8Impl : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ hM0Impl]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h8Impl
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have hMatrixBound : j₂ + (icc_2 (1 / 20) h₀ : ℤ) < j₃ - icc_2 (1 / 20) h₀ := by
    have : ((j₂ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have hLeMulOfOneLeRight_2 : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have hSLeAdd : ∀ s : ℤ, j₂ - (icc_2 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + icc_2 (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have h1Impl : (j₂ : ℝ) - (icc_2 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (icc_2 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h1Impl hh.le
    have prodEqMul := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at prodEqMul
    exact mulLeExp_3 hβ' hXLePow (by linarith) (by linarith)
  have hByIdentity_137 : ∀ s : ℤ, j₃ - (icc_2 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + icc_2 (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have h1Impl : (j₃ : ℝ) - (icc_2 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (icc_2 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h1Impl hh.le
    have prodEqMul := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at prodEqMul
    exact mulLeExp_3 hβ' hOneStrictBound_4 (by linarith) (by linarith)
  have hExpIdentity_80 : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (icc_2 (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + icc_2 (1 / 20) h₀ ∧ j₃ - (icc_2 (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + icc_2 (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * logInProof_176 μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := logIffExp_3 he hh hh' hβ' hMatrixBound hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact hSLeAdd _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [hvImpl]; exact hByIdentity_137 _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * logInProof_176 μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, hvImpl]; exact (hpq α hα).2.2.2.2 μ hμ
  have hvj : ∀ α < A, β' * Real.exp (((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [hvImpl]; exact hExpIdentity_80 _ _ (hpq α hα).2.2.1
  have hLatticeEqBy : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have hValuationEqZeroLtIff_2 : ∀ α < A, 0 < u α := fun α hα => by linarith [hLatticeEqBy α hα]
  have hValuationEqZeroLtIff_3 : ∀ α < A, 0 < v α := fun α hα => by linarith [hLatticeEqBy α hα, huv α hα]
  obtain ⟨iA, hIABound⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨tA, htA⟩ : ∃ tA : ℕ → ℕ, ∀ α, tA α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [hIABound]; exact uLeExp hHIdentity (hLatticeEqBy α hα) hEqInProof_45
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (tA α * g.η) ∧
      g.β * Real.exp (tA α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact uLeExp hHIdentity (le_trans (hLatticeEqBy α hα) (huv α hα)) hEqInProof_45
  have hitImpl : ∀ α < A, iA α ≤ tA α := fun α hα => by
    rw [hIABound, htA]; exact logBound_247 hHIdentity (hValuationEqZeroLtIff_2 α hα) (huv α hα) hEqInProof_45
  have htKImpl : ∀ α < A, tA α ≤ g.K := fun α hα => by
    rw [htA]; exact logLeK hHIdentity (hValuationEqZeroLtIff_3 α hα) hEqInProof_45 (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, logInProof_176 μ ∈ Set.Icc 0 1 := logMemIcc he hh hh' j₂ j₃
  have htrans : ∀ μ, 0 < μ → 0 < logInProof_176 μ → logInProof_176 μ < 1 →
      (β' * Real.exp (((j₂ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases mapRingHomGt he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hLe_94 := hExpIdentity_80 (j₂ - icc_2 (1 / 20) h₀) (j₂ + icc_2 (1 / 20) h₀) (by omega)
  have hLe_92 := hExpIdentity_80 (j₃ - icc_2 (1 / 20) h₀) (j₃ + icc_2 (1 / 20) h₀) (by omega)
  have hLogExp : ∀ s : ℤ, Real.log (β' * Real.exp (((s + icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [logIdentity_41 hβ', logIdentity_41 hβ']
    push_cast
    linarith
  have hPowEqFieldSimp : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, tA, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have hHh_3 : (0.8 : ℝ) = 4 / 5 := by norm_num
    have hAddEqValuation : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [hHh_3, hAddEqValuation]
    have hMatrixDistinct := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have hExpIdentity_72 : 0 ≤ M * Real.exp g.η := by positivity
    have hExpIdentity_76 : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨hitImpl α hα, htKImpl α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (rangeLeLog_6 g (φ := logInProof_176) (measurableInProof_3 _ _ _ _ _ _) hx htrans hP₁ hP₂
      hLe_94 hLe_92 u v iA tA hI hValuationEqZeroLtIff_2 hValuationEqZeroLtIff_3 hU hV hitImpl) ?_
    linarith [hLogExp j₂, hLogExp j₃]
  · refine ioiLeRange g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v tA hI
      (fun α hα => (hV α hα).1)
    · show logInProof_12 e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [logInProof_12, if_neg (not_lt.2 hμ)]
    · have h1 := expStrictBound_4 he hh hβ' j₂ j₃ hμ h0
      have h2 := (hByIdentity_137 (j₃ + icc_2 (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (rangeLeLog_5 g (φ := logInProof_176) (ψ := realInProof_137) (measurableInProof_3 _ _ _ _ _ _) hx
      htrans hP₁ hP₂ hLe_94 hLe_92 u v iA hI hValuationEqZeroLtIff_2 hU hMulLeAdd ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨logIdentity_22 he hh hh' hβ' hLeMulOfOneLeRight_2 hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (hvj α hα)⟩
        have e1 : Real.exp (((icc_2 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          expBound_29 (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨logEqZero_6 he hh hβ' j₂ hμ0 (le_trans (hExpIdentity_80 _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 hExpEqBy_10 (Real.exp_pos _).le (by positivity)
        have h3 := (hByIdentity_137 (j₃ - icc_2 (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [hLogExp j₂, hLogExp j₃]
  · intro μ hμ
    refine logEqZero_7 he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(icc_2 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      expBound_32 (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end ZeroFreeHalfPlane
