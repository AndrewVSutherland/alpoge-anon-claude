module
public import P.ResidueBoxFamilies.ParameterRegimes.AlgebraMapMatrixSqrtData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition.NSideTheory_2
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory ArtinLSeries.FilterExpCondition


namespace CastEmbeddingCastEmbeddingApplyTheory_2

theorem icoEqExp_2 (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem logNonneg_42 {η : ℝ} (hη : 0 < η) : 0 ≤ logInProof_3 η := by
  unfold logInProof_3
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem expBound_38 {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) : Real.exp (logInProof_3 η * η) ≤ 2 := by
  have hc : ((logInProof_3 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold logInProof_3
    exact Int.ceil_lt_add_one _
  have h1 : (logInProof_3 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (logInProof_3 η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (logInProof_3 η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem valueNonneg_414 (P : MatrixInProof) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold MatrixInProof.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem matrixLeOne_2 (d : ℤ → ℕ) : ∀ j k, MatrixInProof.matrixInProof_42 d j k ≤ 1 := by
  intro j k
  unfold MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem logLeM (P : MatrixInProof) {η : ℝ} (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (logInProof_3 η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (logInProof_3 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (logInProof_3 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold MatrixInProof.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (logInProof_3 η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, logInProof_3 η = T := ⟨_, (Int.toNat_of_nonneg (logNonneg_42 hη)).symm⟩
    have he := expBound_38 hη hOneBound_22
    rw [hT] at he ⊢
    rw [icoEqExp_2]
    push_cast at he
    linarith
  calc P.wt η m 0 (logInProof_3 η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem matrixEqRange_13 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, MatrixInProof.wt (matrixInProof_106 m f (ℓ, i)) η m 0 (logInProof_3 η) * g (ℓ, i).2 =
      elimInrDep_3 η m f i * g i := by
    intro i
    rw [elimInrDep_3, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => elimInrDep_3 η m f s * g s) (m + 1)

end CastEmbeddingCastEmbeddingApplyTheory_2

theorem matrixMatrixIdentity_3 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (hOneBound_22 : η ≤ 1 / 100) (hIcoInclusion : AddMonoidAlgebraCondition η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (heImpl : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (hE0 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (hMBound_6 : (m : ℝ) ≤ Θ) :
    matrixMatrix_3 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) =
      matrixMatrix_3 h η m f e' E ∧
    0 ≤ matrixMatrix_3 h η m f e E ∧
    matrixMatrix_3 h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ elimInrDep_3 η m f s) ∧ ∀ s, elimInrDep_3 η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) := fun α =>
    CastEmbeddingCastEmbeddingApplyTheory_2.valueNonneg_414 _ hη m 0 (logInProof_3 η)
  have hw1 : ∀ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) ≤ m := fun α =>
    CastEmbeddingCastEmbeddingApplyTheory_2.logLeM _ hη hOneBound_22 m (CastEmbeddingCastEmbeddingApplyTheory_2.matrixLeOne_2 _)
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), elimInrDep_3 η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * ((e' α.2 : ℝ) - e α.2) :=
      (CastEmbeddingCastEmbeddingApplyTheory_2.matrixEqRange_13 η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold matrixMatrix_3
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) hAlgebraMapNeZero
    unfold matrixMatrix_3
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) hE0
    linarith
  · have htermImpl : ∀ α : Λ × Fin (m + 1),
        MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans hMBound_6) (heImpl _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => htermImpl α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hE2Impl : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hE2Impl (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold matrixMatrix_3
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => CastEmbeddingCastEmbeddingApplyTheory_2.valueNonneg_414 _ hη m 0 (logInProof_3 η)
  · intro s
    calc elimInrDep_3 η m f s ≤ ∑ castEmbeddingApply : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => CastEmbeddingCastEmbeddingApplyTheory_2.logLeM _ hη hOneBound_22 m (CastEmbeddingCastEmbeddingApplyTheory_2.matrixLeOne_2 _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinLSeries.FilterExpCondition.NSideTheory_2
