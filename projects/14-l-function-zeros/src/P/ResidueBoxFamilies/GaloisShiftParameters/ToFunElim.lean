module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ExpLeIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.CeilNonnegHxposTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

def toFunElim_6 (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem inlEqSub {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    toFunElim_6 N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem matrixIdentity_573 {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    matrixInProof_106 r (fun α : Fin N × Fin M' => g α.1) (toFunElim_6 N r M' (Sum.inl a)) =
      MatrixInProof.matrixInProof_42 fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [inlEqSub]
  unfold matrixInProof_106 artinLSeries_10
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem inlEqPow_2 {N r M' : ℕ} (e₀ EsImpl : ℕ) (a : Fin N × Fin r × Fin M') :
    artinLSeries_13 r (artinLSeries_16 e₀ EsImpl) (toFunElim_6 N r M' (Sum.inl a)) = 2 ^ EsImpl := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [inlEqSub]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else EsImpl) = 2 ^ EsImpl
  simp [h1]

theorem matrixLog_11 {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hIcoInclusion : AddMonoidAlgebraCondition η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (matrixInProof_106 m f α).SubringLamCondition m 0 (logInProof_3 η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold MatrixInProof.SubringLamCondition matrixInProof_106 artinLSeries_10 MatrixInProof.matrixInProof_42
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt hjj h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have hfkImpl := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k hNeInProof
    dsimp only at hNeInProof
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at hNeInProof
    have rEqZero : f α.1 k ≠ 0 := by omega
    obtain ⟨hk0Impl, hexpImpl⟩ := hIcoInclusion α.1 k rEqZero
    refine ⟨hk0Impl, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) hexpImpl
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold logInProof_3
    exact Int.lt_ceil.mpr (by linarith)

theorem logNonneg_49 {η : ℝ} (hη : 0 < η) : 0 ≤ logInProof_3 η := by
  unfold logInProof_3
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem logLeOne_5 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) : (logInProof_3 η : ℝ) * η ≤ 1 := by
  unfold logInProof_3
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem matrixLeMul_25 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) ≤ 3 * m := by
  have hd : ∀ k, artinLSeries_10 m f α k ≤ m := fun k => by
    unfold artinLSeries_10
    have := hf α.1 k
    have := α.2.isLt
    omega
  have hPolynomialGtAlgebraMap := logNonneg_49 hη
  have hLogEqBy_42 := logLeOne_5 hη hOneBound_22
  have hc : (((logInProof_3 η).toNat : ℕ) : ℝ) = (logInProof_3 η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hPolynomialGtAlgebraMap
  have hsum := CastEmbeddingCastEmbeddingApplyTheory.icoEqExp η (logInProof_3 η).toNat
  rw [Int.toNat_of_nonneg hPolynomialGtAlgebraMap, hc] at hsum
  have he : Real.exp ((logInProof_3 η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr hLogEqBy_42).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold matrixInProof_106
  rw [CastEmbeddingCastEmbeddingApplyTheory.matrixEqIco _ η m 0 (logInProof_3 η) hd]
  calc ∑ k ∈ Finset.Ico 0 (logInProof_3 η), (artinLSeries_10 m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (logInProof_3 η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (CastEmbeddingCastEmbeddingApplyTheory.expNonneg hη.le k)
    _ = m * (Real.exp ((logInProof_3 η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem matrixMatrixLeCard {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    matrixMatrix_3 h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold matrixMatrix_3
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL0Impl : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) hl2Impl) (hL 0)
  have htermImpl : ∀ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := matrixLeMul_25 hη hOneBound_22 f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hl2Impl
    calc MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * e α.2 * Real.log 2
        = MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => htermImpl α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.CeilNonnegHxposTheory
