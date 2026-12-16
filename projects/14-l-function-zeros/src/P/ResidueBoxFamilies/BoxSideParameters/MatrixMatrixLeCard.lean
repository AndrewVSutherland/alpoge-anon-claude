module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.BoxSideParameters.SideN
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.CeilNonnegPowLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles ArtinLSeries.RampProfiles.NSideTheory

open Classical

theorem powLeLeTrans {c c' : ℕ} {Θ h η : ℝ} {sc : UltrafilterTendstoAtTopRepData} {n M M' : ℕ} (hs : PowLeNamesEtaSideData c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : PowLeNamesEtaBoxData c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  oneLeMulOfOneLeOfOneLe := by rw [hn]; exact hs.oneLeMulOfOneLeOfOneLe
  hT := hs.hT
  subringMembershipIdentity := hs.subringMembershipIdentity
  arithmeticPos := hs.arithmeticPos
  hNBound := by rw [hn]; exact hs.hNBound

theorem expBound_38 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 10000) : Real.exp (logInProof_3 η * η) ≤ 2 := by
  have h1 : (logInProof_3 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold logInProof_3; exact (Int.ceil_lt_add_one _).le
  have h2 : (logInProof_3 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (logInProof_3 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem logNonneg_49 {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ logInProof_3 η := by
  unfold logInProof_3
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem matrixLeM (a : MatrixInProof) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 10000) (m : ℕ) :
    MatrixInProof.wt a η m 0 (logInProof_3 η) ≤ m := by
  calc MatrixInProof.wt a η m 0 (logInProof_3 η) ≤ m * (Real.exp (logInProof_3 η * η) - 1) :=
        matrixLeExp a ha hη.le m (logNonneg_49 hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [expBound_38 hη hOneBound_22]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem matrixLeOne_2 (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : MatrixInProof.matrixInProof_42 f j k ≤ 1 := by
  unfold MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem matrixMatrixLeCard {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    matrixMatrix_3 h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold matrixMatrix_3
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htermImpl : ∀ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := matrixLeM (matrixInProof_106 m f α) (fun j k => matrixLeOne_2 _ j k) hη hOneBound_22 m
    have hw0 := valueNonneg_26 (matrixInProof_106 m f α) hη.le m 0 (logInProof_3 η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) differentiableOnEqExp
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => htermImpl α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith
