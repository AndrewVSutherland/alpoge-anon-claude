module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.HrangeHRTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter


private theorem aevalIdentityLePow_3 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (hZImpl : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |aevalIdentity_6 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have htermImpl : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (hZImpl j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : aevalIdentity_6 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => htermImpl j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem oneLePow_39 {Φ : Type} {m : ℕ} (v : SpecAlgebraicClosureCarrier) (hvImpl : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) (F₀ : ℤ) (hF₀ : 0 ≤ F₀) (hx : ∀ α, |x α| ≤ F₀)
    (p : Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) :
    |artinLSeriesFilter_3 v i x p| ≤ (m + 1) * 4 ^ m * F₀ := by
  rcases hvImpl with rfl | rfl | rfl
  · exact aevalIdentityLePow_3 (-1) (by norm_num) _ F₀ (fun j => hx _) _
  · exact aevalIdentityLePow_3 (-2) (by norm_num) _ F₀ (fun j => hx _) _
  · have h1 : F₀ ≤ (m + 1) * 4 ^ m * F₀ := by
      have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    exact (hx _).trans h1

private theorem castLELeMatrix {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {qInProof : ℝ} (h1 : 1 ≤ qInProof)
    (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (v : SpecAlgebraicClosureCarrier) (hvImpl : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (hX : IsUniformLocal X) :
    H (fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o))) ≤
      Real.log 2 + κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * qInProof)) := by
  classical
  set F₀ : ℤ := ⌊qInProof⌋ with memIcc_4
  have hLeFloorIdentity_2 : 1 ≤ F₀ := Int.le_floor.mpr (by simpa using h1)
  have hFloorLeIdentity : (F₀ : ℝ) ≤ qInProof := Int.floor_le qInProof
  have hx : ∀ x α, |matrixInProof_47 𝓔 N x α| ≤ F₀ := fun x α =>
    Int.le_floor.mpr (by rw [Int.cast_abs]; exact hR x α)
  set F : ℤ := (m + 1) * 4 ^ m * F₀ with hArgIdentity
  have hmem : ∀ x p, artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N x) p ∈ Finset.Icc (-F) F := by
    intro x p
    have h := oneLePow_39 v hvImpl i (matrixInProof_47 𝓔 N x) F₀ (by omega) (hx x) p
    rw [abs_le] at h
    exact Finset.mem_Icc.mpr h
  let g : CoeffEvalCondition 𝓔 N → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) :=
    fun x p => ⟨artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N x) p, hmem x p⟩
  have hLoc : Loc (fun o => g (X o)) := Loc.comp hX.1 g
  have hfunImpl : H (fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o))) ≤ H (fun o => g (X o)) := by
    refine logIdentityCardBoundLe hLoc fun ω ω' h => ?_
    funext p
    have := congrArg Subtype.val (congrFun h p)
    simpa [g] using this
  have hF1Impl : 1 ≤ F := by
    have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hIccEqIco : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have hIccEqAdd : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by exact_mod_cast hIccEqIco
  have hdom : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) ≤ κ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) =
      (Finset.Icc (-F) F).card ^ Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have hSubMemIdeal : (F : ℝ) ≤ (m + 1) * 4 ^ m * qInProof := by
    rw [hArgIdentity]; push_cast
    exact mul_le_mul_of_nonneg_left hFloorLeIdentity (by positivity)
  have hPowEqBy_260 : (1 : ℝ) ≤ F := by exact_mod_cast hF1Impl
  have hle : 2 * (F : ℝ) + 1 ≤ 3 * ((m + 1) * 4 ^ m * qInProof) := by linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log (2 * (F : ℝ) + 1) := Real.log_nonneg (by linarith)
  have differentiableOnEqExp := Real.log_le_log (by linarith) hle
  have hCardEqBy_136 : (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) ≤ κ * (m + 1) := by
    exact_mod_cast hdom
  have hlc : Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) ≤
      κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * qInProof)) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, hIccEqAdd]
    calc (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) * Real.log (2 * (F : ℝ) + 1)
        ≤ (κ * (m + 1)) * Real.log (2 * (F : ℝ) + 1) := mul_le_mul_of_nonneg_right hCardEqBy_136 hAlgebraMapNeZero
      _ ≤ κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * qInProof)) :=
          mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have hc0 : 0 ≤ Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, hIccEqAdd]
    positivity
  have hCardEqBy := binEntropyBound_2 hLoc (fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hq0Impl := ExportDependsOnTheory.valueNonneg_6 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hq1Impl := ExportDependsOnTheory.oneBound_8 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hb := Real.binEntropy_le_log_two (p := eventProbability (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hqc := mul_le_of_le_one_left hc0 hq1Impl
  linarith

theorem logLeCoeffCondition : ∃ C : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (Θ qInProof : ℝ),
    100 ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ o : ℝ, 0 < o → o ≤ 1 → ∀ R : ℝ, Θ ^ C * (1 + Real.log o⁻¹) ≤ R →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) R o := by
  refine ⟨8, ?_⟩
  intro w κ m N _ 𝓔 Θ qInProof hΘ hLe_51 hMBound_6 matrixInProof_955 hLogLePow_15 o ho hPrimrecSuccIdentity R hR v hvImpl
  set maxInProof_122 : ℝ := max qInProof 1 with hMatrixEqLeTrans_5
  have h1 : 1 ≤ maxInProof_122 := le_max_right _ _
  have hR' : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ maxInProof_122 := fun x α => (matrixInProof_955 x α).trans (le_max_left _ _)
  have hFinrankIdentity_3 : Real.log maxInProof_122 ≤ Θ ^ 2 := by
    rcases le_total qInProof 1 with h | h
    · rw [hMatrixEqLeTrans_5, max_eq_right h, Real.log_one]; positivity
    · rw [hMatrixEqLeTrans_5, max_eq_left h]; exact hLogLePow_15
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set σ : ℝ := 3 * Θ ^ 2 with hRoots_5
  have hσ : 1 ≤ σ := by nlinarith
  have hL : Real.log (3 * ((m + 1) * 4 ^ m * maxInProof_122)) ≤ 2 * Θ ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have a1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log ((m : ℝ) + 1) ≤ (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have a3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a4Impl : (m : ℝ) * Real.log 4 ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  have hL0Impl : 0 ≤ Real.log (3 * ((m + 1) * 4 ^ m * maxInProof_122)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hH : ∀ X : MixedSampleSpace → CoeffEvalCondition 𝓔 N, IsUniformLocal X → ∀ i < m,
      H (fun o => artinLSeriesFilter_3 v i (matrixInProof_47 𝓔 N (X o))) ≤ σ ^ 2 := by
    intro X hX i _
    refine (castLELeMatrix h1 hR' v hvImpl i X hX).trans ?_
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by positivity) (by linarith)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * maxInProof_122)) ≤ Θ * (Θ + 1) * (2 * Θ ^ 2) :=
      mul_le_mul e1 hL hL0Impl (by positivity)
    have l2Impl : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have e3Impl : Θ * (Θ + 1) * (2 * Θ ^ 2) + 1 ≤ σ ^ 2 := by
      rw [hRoots_5]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    linarith
  set δ : ℝ := o / (4 * (m + 1)) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hPrimrecSuccEqZero_13 : δ * (4 * (m + 1)) = o := by rw [hAddIdentity_8]; field_simp
  have hδ₁ : δ ≤ 1 := by nlinarith
  have h := ArtinLSeries.BelowInProof.logLeCoeffCondition (w := w) v (matrixInProof_47 𝓔 N) (padicIntDistinct v) hσ hδ hδ₁ hH
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have hMemIcc : (0 : ℝ) ≤ ((padicIntDistinct v : ℝ≥0) : ℝ) := (padicIntDistinct v).2
  have hErrBound : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ) ≤ o := by
    have : (m : ℝ) * δ ≤ o / 4 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have hLogEqLogNonneg_128 : 0 ≤ Real.log o⁻¹ := Real.log_nonneg (one_le_inv₀ ho |>.mpr hPrimrecSuccIdentity)
  have hLogIdentity_74 : Real.log (σ / δ) = Real.log σ + Real.log (4 * (m + 1)) + Real.log o⁻¹ := by
    have : σ / δ = σ * (4 * (m + 1)) * o⁻¹ := by rw [hAddIdentity_8]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hLogEqLogNonneg_14 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hltInProof : Real.log (4 * ((m : ℝ) + 1)) ≤ 4 * (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogEqLogNonneg_22 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogEqLogNonneg_38 : 0 ≤ Real.log (4 * ((m : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have hA0Impl : 0 ≤ 1 + Real.log (σ / δ) := by rw [hLogIdentity_74]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 4 * Θ ^ 2 * (1 + Real.log o⁻¹) := by
    rw [hLogIdentity_74]; rw [hRoots_5] at hLogEqLogNonneg_14
    have : (1 : ℝ) ≤ 4 * Θ ^ 2 := by nlinarith
    nlinarith
  have hrange : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ R := by
    have k1Impl : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have k2Impl : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹))) :=
      mul_le_mul hMBound_6 k1Impl (by positivity) (by linarith)
    have k3 : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) :=
      mul_le_mul algebraMapInProof_149 k2Impl (by positivity) (by norm_num)
    have k4 : 4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) = 960 * Θ ^ 5 * (1 + Real.log o⁻¹) := by
      rw [hRoots_5]; ring
    have k5 : 960 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (960 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 960 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have k6 : 960 * Θ ^ 5 * (1 + Real.log o⁻¹) ≤ Θ ^ 8 * (1 + Real.log o⁻¹) :=
      mul_le_mul_of_nonneg_right k5 (by positivity)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, StepCondition.mono hu hrange, hd.trans hErrBound⟩

end ArtinLSeries.Filter.HrangeHRTheory
