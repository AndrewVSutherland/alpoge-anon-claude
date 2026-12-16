module

public import P.ResidueConePoints.GaloisConjugateShifts.Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace finrankIdentityLowRange

theorem matrixLeOne_3 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem unfoldSumApply {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    (matrixOfApply_2 (n := n) f h η t j μ : ℝ) ≤ n := by
  have hle : matrixOfApply_2 (n := n) f h η t j μ ≤ (n : ℝ≥0) := by
    unfold matrixOfApply_2
    rw [Finset.sum_apply, Finset.sum_apply]
    calc _ ≤ ∑ cardCardUniv : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => matrixLeOne_3 _ _ _ _ _
      _ = n := by simp
  exact_mod_cast hle

theorem unfoldMatrixEq_4 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) :
    matrixOfApply f h η β j μ = 0 ∨ matrixOfApply f h η β j μ = 1 := by
  unfold matrixOfApply MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem hLtExp {N n M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t))
    (hh : 0 < h) (hη : 0 < η) (β : Fin N × Fin n × Fin M) {j : ℕ} {μ : ℝ} (hNeInProof : matrixOfApply f h η β j μ ≠ 0) :
    h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_cases hμ : 0 < μ
  swap
  · exact absurd (by simp [matrixOfApply, MatrixInProof.of_applyInProof, hμ]) hNeInProof
  by_cases hj : j < f β.1 (⌈Real.log (μ / h) / η⌉ - 1) - β.2.1
  swap
  · exact absurd (by simp [matrixOfApply, MatrixInProof.of_applyInProof, MatrixInProof.matrixInProof_42, hμ, hj]) hNeInProof
  have hf : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by omega
  obtain ⟨hK0, logInProof_169⟩ := (hIcoInclusion β.1).2 _ hf
  have hx0 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 (by omega)
  have differentiableOnEqExp : Real.log (μ / h) = Real.log (μ / h) / η * η := by field_simp
  have hOneStrictBound_6 : Real.log (μ / h) ≤ β₀ := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) = (⌈Real.log (μ / h) / η⌉ : ℝ) := by push_cast; ring
    rw [h1] at logInProof_169
    rw [differentiableOnEqExp]
    exact le_trans (mul_le_mul_of_nonneg_right (Int.le_ceil _) hη.le) logInProof_169
  constructor
  · by_contra hle
    push_neg at hle
    have h2 : Real.log (μ / h) ≤ 0 := Real.log_nonpos (div_nonneg hμ.le hh.le) ((div_le_one hh).2 hle)
    have h3 : 0 < Real.log (μ / h) / η * η := mul_pos hx0 hη
    linarith
  · have h2 : μ / h ≤ Real.exp β₀ := by
      rw [← Real.log_le_iff_le_exp (div_pos hμ hh)]
      exact hOneStrictBound_6
    rwa [div_le_iff₀ hh, mul_comm] at h2

theorem lamNonneg_4 {β₀ h μ : ℝ} (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (h1 : h < μ) (h2 : μ ≤ h * Real.exp β₀) :
    (32 / 100 : ℝ) ≤ 1 - 2 * μ / (3 * h) ∧ 1 - 2 * μ / (3 * h) ≤ 1 / 3 := by
  have he : Real.exp β₀ ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 hβ₀
  have he2Impl : Real.exp (1 / 100) < 1 / (1 - 1 / 100) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have hr : μ / h ≤ 100 / 99 := by
    rw [div_le_iff₀ hh]
    have : Real.exp β₀ ≤ 100 / 99 := by norm_num at he2Impl; linarith
    nlinarith
  have hr1 : 1 < μ / h := (one_lt_div hh).2 h1
  have heq : 2 * μ / (3 * h) = 2 / 3 * (μ / h) := by field_simp
  rw [heq]
  constructor <;> linarith

theorem sliceEqOne {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) {a : ℕ → ℝ → ℝ≥0} {α j : ℕ} {μ x : ℝ}
    (ha : x ≤ (a j μ : ℝ)) (hα : ((α : ℝ) + 1) * Θ / D ≤ x) : slice D Θ a α j μ = 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : (α : ℝ) + 1 ≤ D * a j μ / Θ := by
    rw [le_div_iff₀ hΘ]
    rw [div_le_iff₀ hDr] at hα
    nlinarith
  unfold slice
  apply min_eq_left
  rw [← Real.toNNReal_one]
  exact Real.toNNReal_le_toNNReal (by linarith)

theorem sliceEqZero {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) {a : ℕ → ℝ → ℝ≥0} {α j : ℕ} {μ x : ℝ}
    (ha : (a j μ : ℝ) ≤ x) (hα : x ≤ (α : ℝ) * Θ / D) : slice D Θ a α j μ = 0 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : D * a j μ / Θ ≤ α := by
    rw [div_le_iff₀ hΘ]
    rw [le_div_iff₀ hDr] at hα
    nlinarith
  unfold slice
  rw [Real.toNNReal_of_nonpos (by linarith)]
  simp

end finrankIdentityLowRange

section SignTypeValCondition

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem sliceInProof_6 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (hi : 4 * (i : ℕ) ≤ r)
    {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) (α : ℕ) (hα : 22 * (k : ℝ) ≤ α * Θ / D)
    (hα' : (α + 1) * Θ / D ≤ 29 * (k : ℝ)) :
    slice D Θ (artinLSeries_7 (n := k) f h η r h β i) α = matrixOfApply f h η β := by
  funext j μ
  have hr' : (r : ℝ) = 50 * k := by exact_mod_cast hr
  have hi' : 4 * ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases finrankIdentityLowRange.unfoldMatrixEq_4 f h η β j μ with hb | hb
  · rw [hb]
    refine finrankIdentityLowRange.sliceEqZero hΘ hD (x := 22 * k) ?_ hα
    simp only [artinLSeries_7, matrixZModToNNReal, hb, mul_zero, add_zero]
    exact (finrankIdentityLowRange.unfoldSumApply f h η β.1 j μ).trans (by linarith)
  · rw [hb]
    refine finrankIdentityLowRange.sliceEqOne hΘ hD (x := 29 * k) ?_ hα'
    obtain ⟨hμ1, coeffFinsupp_4⟩ := finrankIdentityLowRange.hLtExp hIcoInclusion hh hη β (by rw [hb]; exact one_ne_zero)
    obtain ⟨hc1, -⟩ := finrankIdentityLowRange.lamNonneg_4 hβ₀ hh hμ1 coeffFinsupp_4
    simp only [artinLSeries_7, matrixZModToNNReal, hb, mul_one, NNReal.coe_add]
    have hρ : 25 / 2 * (k : ℝ) ≤ ArtinLSeries.ProjectiveLineCones.matrixZMod r i := by
      unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
      linarith
    have hm := mul_le_mul hc1 hρ (by positivity) (by linarith)
    have hT : 29 * (k : ℝ) ≤ (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r i).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal']
      apply le_max_of_le_left
      linarith
    have hc : (0 : ℝ) ≤ (matrixOfApply_2 (n := k) f h η β.1 j μ : ℝ) := NNReal.coe_nonneg _
    linarith

theorem sliceInProof_8 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (hi : 4 * (i : ℕ) ≤ r)
    {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (hD : 0 < D) (α : ℕ) (hα : 22 * (k : ℝ) ≤ α * Θ / D) :
    slice D Θ (artinLSeries_7 (n := k) f h η r h β (Fin.rev i)) α = 0 := by
  funext j μ
  simp only [Pi.zero_apply]
  have hr' : (r : ℝ) = 50 * k := by exact_mod_cast hr
  have hi' : 4 * ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcc := finrankIdentityLowRange.unfoldSumApply (n := k) f h η β.1 j μ
  refine finrankIdentityLowRange.sliceEqZero hΘ hD (x := 22 * k) ?_ hα
  rcases finrankIdentityLowRange.unfoldMatrixEq_4 f h η β j μ with hb | hb
  · simp only [artinLSeries_7, matrixZModToNNReal, hb, mul_zero, add_zero]
    linarith
  · obtain ⟨hμ1, coeffFinsupp_4⟩ := finrankIdentityLowRange.hLtExp hIcoInclusion hh hη β (by rw [hb]; exact one_ne_zero)
    obtain ⟨hc1, -⟩ := finrankIdentityLowRange.lamNonneg_4 hβ₀ hh hμ1 coeffFinsupp_4
    simp only [artinLSeries_7, matrixZModToNNReal, hb, mul_one, NNReal.coe_add]
    have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.2
    have hAevalIdentity_8 : (((Fin.rev i : Fin (r + 1)) : ℕ) : ℝ) = r - i := by
      rw [Fin.val_rev, show r + 1 - ((i : ℕ) + 1) = r - (i : ℕ) by omega, Nat.cast_sub hir]
    have hρ : ArtinLSeries.ProjectiveLineCones.matrixZMod r (Fin.rev i) ≤ -(25 / 2 * (k : ℝ)) := by
      unfold ArtinLSeries.ProjectiveLineCones.matrixZMod
      rw [hAevalIdentity_8]
      linarith
    have kInProof : ArtinLSeries.ProjectiveLineCones.matrixZMod r (Fin.rev i) ≤ 0 := by linarith
    have hm : (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r (Fin.rev i) ≤ 32 / 100 * ArtinLSeries.ProjectiveLineCones.matrixZMod r (Fin.rev i) := by
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc1) kInProof
      nlinarith
    have hT : (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinLSeries.ProjectiveLineCones.matrixZMod r (Fin.rev i)).toNNReal : ℝ) ≤ 21 * k := by
      rw [Real.coe_toNNReal']
      exact max_le (by linarith) (by positivity)
    linarith

open Classical in
def univFilter_18 (k r D : ℕ) (Θ : ℝ) : Finset (Fin (r + 1) × Fin D) :=
  Finset.univ.filter fun x => 4 * (x.1 : ℕ) ≤ r ∧ 22 * (k : ℝ) ≤ (x.2 : ℕ) * Θ / D ∧
    ((x.2 : ℕ) + 1) * Θ / D ≤ 29 * (k : ℝ)

theorem univLeUnivFilter {r D : ℕ} (hk : 1 ≤ k) (hr : r = 50 * k) (hD : 2 ^ 10 ≤ D) :
    (Finset.univ \ univFilter_18 k r D (64 * k)).card ≤ 60 * (univFilter_18 k r D (64 * k)).card := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hD0 : 0 < D := by omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hhi : 29 * D / 64 ≤ D := by omega
  let g1 : Fin (r / 4 + 1) → Fin (r + 1) := fun a => ⟨a, by have := a.isLt; omega⟩
  let g2 : Fin (29 * D / 64 - (22 * D + 63) / 64) → Fin D :=
    fun b => ⟨(22 * D + 63) / 64 + b, by have := b.isLt; omega⟩
  have hg1 : Function.Injective g1 := fun a b hab => Fin.ext (by simpa [g1] using congrArg Fin.val hab)
  have hg2 : Function.Injective g2 := fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab
    simp only [g2] at this
    omega)
  have hsub : (Finset.univ.image g1) ×ˢ (Finset.univ.image g2) ⊆ univFilter_18 k r D (64 * k) := by
    rintro ⟨x1, x2Impl⟩ hx
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hx
    simp only [univFilter_18, Finset.mem_filter, Finset.mem_univ, true_and]
    have hb := b.isLt
    refine ⟨?_, ?_, ?_⟩
    · show 4 * (a : ℕ) ≤ r
      have := a.isLt
      omega
    · show 22 * (k : ℝ) ≤ (((22 * D + 63) / 64 + b : ℕ) : ℝ) * (64 * k) / D
      rw [le_div_iff₀ hDr]
      have h1 : 22 * D ≤ 64 * ((22 * D + 63) / 64 + b) := by omega
      have h2 : (22 * D : ℝ) ≤ 64 * (((22 * D + 63) / 64 + b : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith
    · show ((((22 * D + 63) / 64 + b : ℕ) : ℝ) + 1) * (64 * k) / D ≤ 29 * k
      rw [div_le_iff₀ hDr]
      have h1 : 64 * ((22 * D + 63) / 64 + b + 1) ≤ 29 * D := by omega
      have h2 : 64 * ((((22 * D + 63) / 64 + b : ℕ) : ℝ) + 1) ≤ 29 * D := by exact_mod_cast h1
      nlinarith
  have hK : (r / 4 + 1) * (29 * D / 64 - (22 * D + 63) / 64) ≤ (univFilter_18 k r D (64 * k)).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_image_of_injective _ hg1, Finset.card_image_of_injective _ hg2,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have h1 : 256 * D ≤ 61 * (64 * (29 * D / 64 - (22 * D + 63) / 64)) := by omega
  have hR : r + 1 ≤ 4 * (r / 4 + 1) := by omega
  generalize (univFilter_18 k r D (64 * k)).card = K at hK ⊢
  generalize r / 4 + 1 = R at hK hR
  generalize 29 * D / 64 - (22 * D + 63) / 64 = A at hK h1
  have e1 := Nat.mul_le_mul_right D hR
  have e2 := Nat.mul_le_mul_left (4 * R) h1
  have e3Impl : (r + 1) * D ≤ 61 * K := by nlinarith
  generalize (r + 1) * D = T at e3Impl ⊢
  omega

end SignTypeValCondition

end ArtinLSeries.GaloisConjugateShifts
