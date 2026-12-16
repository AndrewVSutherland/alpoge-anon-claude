module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2
public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.ExpLeIco

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

theorem eLeLog : ∀ (icoInProof_12 δ ϑ β₀ B : ℝ), 0 < δ → 0 < ϑ → 0 < β₀ → β₀ ≤ 1 / 100 →
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (T h : ℝ) (q : ℕ) (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (e₀ EsImpl : ℕ) (E : ℝ),
      100 ≤ T → Real.log T ≤ B * Real.log x → 0 < h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      r ≤ n → 1 ≤ N → 1 ≤ M' → (∀ t k, g t k ≤ r) →
      (∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) →
      x ^ 2 ≤ Real.log q → (2 : ℝ) ^ EsImpl ≤ 2 * q * T ^ 10 → E ≤ icoInProof_12 * n ^ 2 * Real.log n + icoInProof_12 →
      matrixMatrix_3 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E + h ≤
        h * (∑ α : Fin N × Fin n × Fin M',
            MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0 (artinLSeries_8 β₀ η)) * Real.log q +
          (N * n * M' : ℕ) * h * n ^ 2 * ((2 * max icoInProof_12 0 + 2) * Real.log n + δ * Real.log x) := by
  intro icoInProof_12 δ ϑ β₀ B hδ hValuePos_4 filterInProof_54 hAddBound_15
  have hK0 : 0 ≤ max icoInProof_12 0 := le_max_right _ _
  have hBLtP : 0 ≤ max B 0 := le_max_right _ _
  have hX : 0 ≤ (66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ := div_nonneg (by linarith) hδ.le
  refine ⟨max (Real.exp 1) (((66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ + 1) ^ (1 / ϑ)), ?_⟩
  intro x hx η hη hOneBound_22 n hn1 hn2 T h q r N M' g k₀ e₀ EsImpl E hT hTB hh hk0Impl hMulEqBy_111 hrn hN hM hg hw hq submoduleSpanInProof_53 hE
  have hx1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hLogLeLx : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hxpos]; exact hx1
  have shortInProof_3 : (66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ + 1 ≤ (n : ℝ) := by
    have h1 : ((66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ + 1) ^ (1 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
    calc (66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ + 1
        = (((66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ + 1) ^ (1 / ϑ)) ^ ϑ := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hValuePos_4.ne', Real.rpow_one]
      _ ≤ x ^ ϑ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hValuePos_4.le
      _ ≤ n := hn1
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by linarith
  have hSupportHouseEqBy : 66 * max B 0 + 4 * max icoInProof_12 0 + 2 ≤ δ * n := by
    have := (div_le_iff₀ hδ).mp (by linarith : (66 * max B 0 + 4 * max icoInProof_12 0 + 2) / δ ≤ n)
    linarith
  have hValueNonneg_49 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hLqNonneg : 0 ≤ Real.log q := le_trans (sq_nonneg x) hq
  have hln : 0 ≤ Real.log n := Real.log_nonneg hLeTransIdentity_3
  have hCastPosIdentity : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso
      have h2 : x ^ 2 ≤ 0 := by simpa [h0] using hq
      nlinarith
    · exact_mod_cast h0
  have hLogEqBy_55 : (EsImpl : ℝ) * Real.log 2 ≤ Real.log q + 11 * Real.log T := by
    have h1 : Real.log ((2 : ℝ) ^ EsImpl) ≤ Real.log (2 * q * T ^ 10) := Real.log_le_log (by positivity) submoduleSpanInProof_53
    rw [Real.log_pow, Real.log_mul (mul_pos two_pos hCastPosIdentity).ne' (pow_pos (by linarith) 10).ne',
      Real.log_mul two_ne_zero hCastPosIdentity.ne', Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    push_cast at h1
    linarith
  have hLogEqMulNonneg_8 : 0 ≤ (EsImpl : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hc0 : 0 ≤ Real.log q + 11 * Real.log T := by linarith
  have hIcoInProof_4 : (0 : ℝ) ≤ k₀ := by exact_mod_cast hk0Impl
  have hWithZeroIdentity : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hExpEqMulPos : 0 < h * Real.exp (-(k₀ * η)) := mul_pos hh (Real.exp_pos _)
  have hExpEqMulLeOfLeOneRight : h * Real.exp (-(k₀ * η)) ≤ h := mul_le_of_le_one_right hh.le hWithZeroIdentity
  have hT0Impl : 0 ≤ artinLSeries_8 β₀ η := Int.ceil_nonneg (div_nonneg filterInProof_54.le hη.le)
  have hTendstoRpowAtTopIdentity : (artinLSeries_8 β₀ η : ℝ) * η ≤ 1 := by
    have h2 : (artinLSeries_8 β₀ η : ℝ) < β₀ / η + 1 := Int.ceil_lt_add_one (β₀ / η)
    have h3 : (artinLSeries_8 β₀ η : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h2 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h3
    linarith
  have hIcoEqBy_2 : ∑ k ∈ Finset.Ico (0 : ℤ) (artinLSeries_8 β₀ η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 3 := by
    obtain ⟨T', hT'⟩ := Int.eq_ofNat_of_zero_le hT0Impl
    have hMulEqHT_2 : (T' : ℝ) * η ≤ 1 := by rw [hT'] at hTendstoRpowAtTopIdentity; exact_mod_cast hTendstoRpowAtTopIdentity
    rw [hT', CastEmbeddingCastEmbeddingApplyTheory.icoEqExp]
    have := Real.exp_le_exp.mpr hMulEqHT_2
    have := Real.exp_one_lt_d9
    linarith
  have hLogLeR : ∀ (t : Fin N) (j : ℕ),
      MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t (k + k₀) - j) η n 0 (artinLSeries_8 β₀ η) ≤ 3 * n := by
    intro t j
    rw [CastEmbeddingCastEmbeddingApplyTheory.matrixEqIco _ _ _ _ _ (fun k => by have := hg t (k + k₀); omega)]
    calc _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) (artinLSeries_8 β₀ η), (n : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_right _ (CastEmbeddingCastEmbeddingApplyTheory.expNonneg hη.le k)
          have := hg t (k + k₀)
          exact_mod_cast (by omega : g t (k + k₀) - j ≤ n)
      _ = n * ∑ k ∈ Finset.Ico (0 : ℤ) (artinLSeries_8 β₀ η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
          rw [Finset.mul_sum]
      _ ≤ n * 3 := mul_le_mul_of_nonneg_left hIcoEqBy_2 (by linarith)
      _ = 3 * n := by ring
  have hinner : ∀ (t : Fin N) (u : Fin M'),
      ∑ s : Fin (r + 1), h * Real.exp (-(k₀ * η)) *
          (MatrixInProof.wt (matrixInProof_106 r (fun α : Fin N × Fin M' => g α.1) ((t, u), s)) η r 0 (logInProof_3 η) *
            (artinLSeries_16 e₀ EsImpl s : ℝ) * Real.log 2) ≤
        ∑ j : Fin n, h * MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t (k + k₀) - j) η n 0 (artinLSeries_8 β₀ η) *
            (Real.log q + 11 * Real.log T) := by
    intro t u
    have hL := Fin.sum_univ_eq_sum_range (fun s : ℕ => h * Real.exp (-(k₀ * η)) *
          (MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t k + s - r) η r 0 (logInProof_3 η) * (artinLSeries_16 e₀ EsImpl s : ℝ) * Real.log 2)) (r + 1)
    have hR := Fin.sum_univ_eq_sum_range (fun j : ℕ => h * MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t (k + k₀) - j) η n 0
          (artinLSeries_8 β₀ η) * (Real.log q + 11 * Real.log T)) n
    refine le_trans (le_of_eq hL) (le_trans ?_ (le_of_eq hR.symm))
    apply CastEmbeddingCastEmbeddingApplyTheory.rangeBound_54 hrn
    · have hz : MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t k + 0 - r) η r 0 (logInProof_3 η) = 0 := by
        rw [CastEmbeddingCastEmbeddingApplyTheory.matrixEqIco _ _ _ _ _ (fun k => by have := hg t k; omega)]
        exact Finset.sum_eq_zero fun k _ => by
          have := hg t k
          rw [show g t k + 0 - r = 0 by omega]
          simp
      show h * Real.exp (-(k₀ * η)) *
          (MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t k + 0 - r) η r 0 (logInProof_3 η) * (artinLSeries_16 e₀ EsImpl 0 : ℝ) * Real.log 2) ≤ 0
      rw [hz]
      simp
    · intro s hs1 hsr
      show h * Real.exp (-(k₀ * η)) *
          (MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t k + s - r) η r 0 (logInProof_3 η) * (artinLSeries_16 e₀ EsImpl s : ℝ) * Real.log 2) ≤
        h * MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g t (k + k₀) - (r - s)) η n 0 (artinLSeries_8 β₀ η) *
          (Real.log q + 11 * Real.log T)
      have hls : artinLSeries_16 e₀ EsImpl s = EsImpl := by
        unfold artinLSeries_16
        exact if_neg (by omega)
      rw [hls, CastEmbeddingCastEmbeddingApplyTheory.matrixEqIco _ _ _ _ _ (fun k => by have := hg t k; omega),
        CastEmbeddingCastEmbeddingApplyTheory.matrixEqIco _ _ _ _ _ (fun k => by have := hg t (k + k₀); omega)]
      have hsh := CastEmbeddingCastEmbeddingApplyTheory.expLeIco (fun k => g t k + s - r) hη hh k₀ 0 (logInProof_3 η) (β₀ := β₀)
        (fun k hk => by
          have hk' : g t k + s - r ≠ 0 := hk
          exact hw t k (by omega))
      have hCardLeR : ∑ k ∈ Finset.Ico 0 (artinLSeries_8 β₀ η),
            ((g t (k + k₀) + s - r : ℕ) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
          ∑ k ∈ Finset.Ico 0 (artinLSeries_8 β₀ η),
            ((g t (k + k₀) - (r - s) : ℕ) : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_congr rfl fun k _ => by rw [show g t (k + k₀) + s - r = g t (k + k₀) - (r - s) by omega]
      rw [hCardLeR] at hsh
      exact CastEmbeddingCastEmbeddingApplyTheory.mulBoundInProof_199 hsh hh.le
        (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (CastEmbeddingCastEmbeddingApplyTheory.expNonneg hη.le k)) hLogEqMulNonneg_8 hLogEqBy_55
    · intro j
      exact mul_nonneg (mul_nonneg hh.le (CastEmbeddingCastEmbeddingApplyTheory.valueNonneg_26 _ hη.le _ _ _)) hc0
  have hmainImpl : h * Real.exp (-(k₀ * η)) * ∑ α : (Fin N × Fin M') × Fin (r + 1),
        MatrixInProof.wt (matrixInProof_106 r (fun α : Fin N × Fin M' => g α.1) α) η r 0 (logInProof_3 η) * (artinLSeries_16 e₀ EsImpl α.2 : ℝ) *
          Real.log 2 ≤
      h * (∑ α : Fin N × Fin n × Fin M', MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0
          (artinLSeries_8 β₀ η)) * (Real.log q + 11 * Real.log T) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun t _ => ?_
    refine le_trans (Finset.sum_le_sum fun u _ => hinner t u) (le_of_eq ?_)
    exact Finset.sum_comm
  have hPolynomialGtAlgebraMap : 0 ≤ ∑ α : Fin N × Fin n × Fin M', MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (artinLSeries_8 β₀ η) :=
    Finset.sum_nonneg fun α _ => CastEmbeddingCastEmbeddingApplyTheory.valueNonneg_26 _ hη.le _ _ _
  have hWleImpl : ∑ α : Fin N × Fin n × Fin M', MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (artinLSeries_8 β₀ η) ≤ ((N * n * M' : ℕ) : ℝ) * (3 * n) := by
    calc _ ≤ ∑ α : Fin N × Fin n × Fin M', (3 * n : ℝ) := Finset.sum_le_sum fun α _ => hLogLeR α.1 α.2.1
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hcard : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 2 * ((N * n * M' : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hIcoInProof_3 : 1 ≤ n := by exact_mod_cast hLeTransIdentity_3
    have : N * M' * (r + 1) ≤ 2 * (N * n * M') := by
      calc N * M' * (r + 1) ≤ N * M' * (2 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (N * n * M') := by ring
    exact_mod_cast this
  have hMaxEqBy : max E 0 ≤ max icoInProof_12 0 * ((n : ℝ) ^ 2 * Real.log n + 1) := by
    have hnl : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (sq_nonneg _) hln
    have h1 : icoInProof_12 * n ^ 2 * Real.log n + icoInProof_12 ≤ max icoInProof_12 0 * ((n : ℝ) ^ 2 * Real.log n + 1) := by
      have hk : icoInProof_12 ≤ max icoInProof_12 0 := le_max_left _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) hnl]
    exact max_le (by linarith) (mul_nonneg hK0 (by linarith))
  have hExpBound_22 : h * Real.exp (-(k₀ * η)) * (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * E ≤
      h * (2 * ((N * n * M' : ℕ) : ℝ)) * (max icoInProof_12 0 * ((n : ℝ) ^ 2 * Real.log n + 1)) := by
    have hCoeffEqPosOfNeZero : (0 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := Nat.cast_nonneg _
    calc _ ≤ h * Real.exp (-(k₀ * η)) * (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * max E 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hExpEqMulPos.le hCoeffEqPosOfNeZero)
      _ ≤ h * (2 * ((N * n * M' : ℕ) : ℝ)) * max E 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hExpEqMulLeOfLeOneRight hcard hCoeffEqPosOfNeZero hh.le) (le_max_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hMaxEqBy (mul_nonneg hh.le (by positivity))
  have hP1 : (1 : ℝ) ≤ ((N * n * M' : ℕ) : ℝ) := by
    have hIcoInProof_3 : 1 ≤ n := by exact_mod_cast hLeTransIdentity_3
    have : 1 ≤ N * n * M' := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hbrImpl : 33 * max B 0 * (n * Real.log x) + 2 * max icoInProof_12 0 + 1 ≤ δ * n * (n * Real.log x) := by
    have hu : 1 ≤ (n : ℝ) * Real.log x := one_le_mul_of_one_le_of_one_le hLeTransIdentity_3 hLogLeLx
    have ha := mul_le_mul_of_nonneg_right hSupportHouseEqBy (by linarith : (0 : ℝ) ≤ n * Real.log x)
    have hb := mul_nonneg hBLtP (by linarith : (0 : ℝ) ≤ n * Real.log x)
    have hc := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 4 * max icoInProof_12 0 + 2)
    linarith
  have hWT : (∑ α : Fin N × Fin n × Fin M', MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (artinLSeries_8 β₀ η)) * Real.log T ≤ ((N * n * M' : ℕ) : ℝ) * (3 * n) * (max B 0 * Real.log x) := by
    have hB1 : B * Real.log x ≤ max B 0 * Real.log x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    calc _ ≤ (∑ α : Fin N × Fin n × Fin M', MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0
          (artinLSeries_8 β₀ η)) * (max B 0 * Real.log x) := mul_le_mul_of_nonneg_left (hTB.trans hB1) hPolynomialGtAlgebraMap
      _ ≤ _ := mul_le_mul_of_nonneg_right hWleImpl (mul_nonneg hBLtP (by linarith))
  have hQ : 11 * ((∑ α : Fin N × Fin n × Fin M', MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1) η n 0
      (artinLSeries_8 β₀ η)) * Real.log T) + 2 * ((N * n * M' : ℕ) : ℝ) * (max icoInProof_12 0 * ((n : ℝ) ^ 2 * Real.log n + 1)) + 1 ≤
      ((N * n * M' : ℕ) : ℝ) * n ^ 2 * ((2 * max icoInProof_12 0 + 2) * Real.log n + δ * Real.log x) := by
    have hP0 : (0 : ℝ) ≤ ((N * n * M' : ℕ) : ℝ) := by linarith
    have ha := mul_le_mul_of_nonneg_left hbrImpl hP0
    have hb := mul_nonneg hP0 (mul_nonneg (sq_nonneg (n : ℝ)) hln)
    have hc := mul_le_mul_of_nonneg_left hWT (by norm_num : (0 : ℝ) ≤ 11)
    have hd := mul_nonneg hP0 hK0
    linarith
  unfold matrixMatrix_3
  linarith [mul_le_mul_of_nonneg_left hQ hh.le]

theorem addEqIco_2 (β₀ η : ℝ) (n r N : ℕ) (g : Fin N → ℤ → ℕ) (k₀ : ℤ) (hr : r ≤ n)
    (hg : ∀ t k, g t k ≤ r) (hw : ∀ t k, g t k ≠ 0 → 0 ≤ k - k₀ ∧ (k - k₀ + 1) * η ≤ β₀) :
    (∀ t, ArtinLSeriesCondition_3 β₀ η n fun k => g t (k + k₀)) ∧
      icoInProof_2 β₀ η (fun t k => g t (k + k₀)) =
        η * ∑ k ∈ Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉), (∑ t, (g t k : ℝ)) / N := by
  refine ⟨fun t => ⟨fun k => (hg t _).trans hr, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hw t (k + k₀) hk
    refine ⟨by simpa using h1, ?_⟩
    have : ((k + k₀ : ℤ) : ℝ) - k₀ = k := by push_cast; ring
    simpa [this] using h2
  · unfold icoInProof_2 artinLSeries_8
    congr 1
    have : Finset.Ico k₀ (k₀ + ⌈β₀ / η⌉) = (Finset.Ico 0 ⌈β₀ / η⌉).map (addRightEmbedding k₀) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, addRightEmbedding_apply]
      constructor
      · intro hk; exact ⟨k - k₀, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; omega
    rw [this, Finset.sum_map]
    rfl

theorem logBound_239 : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 * n * Real.log x ^ 3 ≤ x ^ 2 := by
  refine ⟨(54 : ℝ) ^ (20 : ℝ), fun x hx n hn => ?_⟩
  have hLogEqLogLeSubOneOfPos : (1 : ℝ) ≤ (54 : ℝ) ^ (20 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hx1 : 1 ≤ x := hLogEqLogLeSubOneOfPos.trans hx
  have hx0 : 0 < x := by linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl : Real.log x ≤ x ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div hx0.le (by norm_num)
  have hc : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have realInProof_36 : Real.log x ^ 3 ≤ 27 * x := by
    calc Real.log x ^ 3 ≤ (x ^ (1 / 3 : ℝ) / (1 / 3)) ^ 3 := pow_le_pow_left₀ hAlgebraMapNeZero hl 3
      _ = 27 * (x ^ (1 / 3 : ℝ)) ^ 3 := by ring
      _ = 27 * x := by rw [hc]
  have memComplSingletonIff : (54 : ℝ) ≤ x ^ (0.05 : ℝ) := by
    have h5 : ((54 : ℝ) ^ (20 : ℝ)) ^ (0.05 : ℝ) = 54 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h5]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hx (by norm_num)
  have hp : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  calc 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x ^ (0.95 : ℝ) * (27 * x) :=
        mul_le_mul (by linarith) realInProof_36 (pow_nonneg hAlgebraMapNeZero 3) (by linarith)
    _ = 54 * (x ^ (0.95 : ℝ) * x) := by ring
    _ ≤ x ^ (0.05 : ℝ) * (x ^ (0.95 : ℝ) * x) := mul_le_mul_of_nonneg_right memComplSingletonIff (mul_nonneg hp hx0.le)
    _ = x ^ 2 := by
      rw [← mul_assoc, ← Real.rpow_add hx0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
      ring

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

