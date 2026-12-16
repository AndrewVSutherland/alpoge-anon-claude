module

public import P.EntropyEstimates.ShiftedEntropyInequality.IntermediateField
public import P.EntropyEstimates.ShiftedEntropyInequality.ToFunSnoc
public import P.EntropyEstimates.ShiftedEntropyInequality.FinrankIdentity2
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData

private lemma revIdentity_3 {S : Type*} [CommRing S] {r : ℕ} (Z : Fin (r + 1) → S) (i : Fin (r + 1)) :
    toSubmoduleAlg 2 Z i = Z i.rev := by
  have h2 : mulEqZero 2 = none := rfl
  simp [toSubmoduleAlg, matrixInProof_317, h2, Matrix.mulVec, dotProduct]

private def zMod_7 {r : ℕ} (z : Fin (r + 1) → ℤ) : Fin (r + 1) → ℤ := fun i => z i.rev

private lemma zModEqA_2 {r : ℕ} (z : Fin (r + 1) → ℤ) : zMod_7 (zMod_7 z) = z := by
  funext i; simp [zMod_7]

private lemma finrankIdentityEqExp {r : ℕ} (s : ℝ) (y : Fin (r + 1) → ℤ) :
    subInProof_6 (finrankIdentity r 2 le_rfl) s (zMod_7 y) = Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * s ^ 2)) := by
  have hsum : ∑ k, (finrankIdentity r 2 le_rfl *ᵥ fun l => ((zMod_7 y l : ℤ) : ℝ)) k ^ 2 =
      matrixInProof_56 r (fun l => (y l : ℝ)) := by
    rw [← matrixIdentity_277 r 2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := finrankIdentityEqMatrix r 2 (le_refl (r + 1)) (fun l => (y l : ℝ)) k
    simp only [Fin.castLE_refl] at h
    rw [← h]
    congr 2
    funext l
    rw [revIdentity_3]
    rfl
  unfold subInProof_6
  rw [hsum]

private lemma valuePos_192 {r : ℕ} (l : Fin (r + 1)) : 0 < sd r 2 l :=
  lt_of_lt_of_le (by positivity) (powBoundInProof_210 r 2 l)

private lemma finrankIdentityEqMul {r : ℕ} (s : ℝ) (l : Fin (r + 1)) :
    s / |finrankIdentity r 2 le_rfl l l| = s * sd r 2 l := by
  have h := finrankIdentityEqCastLE r 2 (le_refl (r + 1)) l
  simp only [Fin.castLE_refl] at h
  rw [h, abs_of_pos (by have := valuePos_192 l; positivity)]
  field_simp

private lemma finrankIdentityNeZero_2 {r : ℕ} (l : Fin (r + 1)) : finrankIdentity r 2 le_rfl l l ≠ 0 := by
  have h := finrankIdentityEqCastLE r 2 (le_refl (r + 1)) l
  simp only [Fin.castLE_refl] at h
  rw [h]
  have := valuePos_192 l
  positivity

private lemma expLeSqrt {r : ℕ} {s : ℝ} (hs : 0 < s) (t : Finset (Fin (r + 1) → ℤ)) :
    ∑ y ∈ t, Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * s ^ 2)) ≤
      ∏ l, (s * sd r 2 l * Real.sqrt (2 * Real.pi) + 1) := by
  have hinj : Set.InjOn (zMod_7 (r := r)) (t : Set _) := fun a _ b _ h => by
    rw [← zModEqA_2 a, h, zModEqA_2]
  have h := sumLeSqrt (finrankIdentity r 2 le_rfl) (fun k l existsDenCast => finrankIdentityEqZero_3 r 2 le_rfl existsDenCast) finrankIdentityNeZero_2 hs
    (t.image zMod_7)
  rw [Finset.sum_image hinj] at h
  simp only [finrankIdentityEqExp, finrankIdentityEqMul] at h
  exact h

private lemma sqrtLeExp_4 {r : ℕ} {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l : Fin (r + 1), 1 ≤ s * sd r 2 l * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin (r + 1) → ℤ), ∏ l, (s * sd r 2 l * Real.sqrt (2 * Real.pi) - 1) ≤
      ∑ y ∈ t, Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * s ^ 2)) + δ := by
  obtain ⟨t, ht⟩ := sqrtLeSum (finrankIdentity r 2 le_rfl) (fun k l existsDenCast => finrankIdentityEqZero_3 r 2 le_rfl existsDenCast)
    finrankIdentityNeZero_2 hs (fun l => by rw [finrankIdentityEqMul]; exact h1 l) hδ
  refine ⟨t.image zMod_7, ?_⟩
  have hinj : Set.InjOn (zMod_7 (r := r)) (t : Set _) := fun a _ b _ h => by
    rw [← zModEqA_2 a, h, zModEqA_2]
  rw [Finset.sum_image hinj]
  simp only [finrankIdentityEqMul] at ht
  convert ht using 3 with z _
  rw [← finrankIdentityEqExp, zModEqA_2]

private lemma expIdentity_204 {r κ : ℕ} (s : ℝ) (Y : Fin κ → Fin (r + 1) → ℤ) :
    Real.exp (-intermediateFieldInProof_8 r κ (fun k l => (Y k l : ℝ)) / (2 * s ^ 2)) =
      ∏ k, Real.exp (-matrixInProof_56 r (fun l => (Y k l : ℝ)) / (2 * s ^ 2)) := by
  rw [← Real.exp_sum]
  congr 1
  simp only [intermediateFieldInProof_8, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]

private lemma rangeIdentity_35 {r κ : ℕ} (s : ℝ) (t : Finset (Fin (r + 1) → ℤ)) :
    ∑ Y ∈ Fintype.piFinset (fun _ : Fin κ => t), Real.exp (-intermediateFieldInProof_8 r κ (fun k l => (Y k l : ℝ)) / (2 * s ^ 2)) =
      (∑ y ∈ t, Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * s ^ 2))) ^ κ := by
  classical
  simp only [expIdentity_204]
  rw [← Finset.prod_univ_sum (fun _ : Fin κ => t)
    (fun _ y => Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * s ^ 2)))]
  simp

private lemma logBound_482 {σ : ℝ} (hσ : 2 ≤ σ) : Real.log σ - 2 / σ ≤ Real.log (σ - 1) := by
  have algebraMapInProof_146 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hσ1 algebraMapInProof_146)
  rw [Real.log_div hσ1.ne' algebraMapInProof_146.ne', inv_div] at h
  have h2 : -(2 / σ) ≤ 1 - σ / (σ - 1) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have e1 : 1 - σ * (σ - 1)⁻¹ = -(σ - 1)⁻¹ := by field_simp; ring
    rw [e1, neg_le_neg_iff, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hσ1 algebraMapInProof_146]
    linarith
  linarith

theorem intermediateFieldLeLog {r κ : ℕ} (hκ : 1 ≤ κ) {R : ℝ} (hR : 0 < R)
    (hσ : ∀ l : Fin (r + 1),
      14 * (((r + 1) * κ : ℕ) : ℝ) ≤ R * sd r 2 l * Real.sqrt (2 * Real.pi)) :
    ∃ E : Finset (Fin κ → Fin (r + 1) → ℤ), E.Nonempty ∧
      (∀ y ∈ E, intermediateFieldInProof_8 r κ (fun k l => (y k l : ℝ)) < 8 * (((r + 1) * κ : ℕ) : ℝ) * R ^ 2) ∧
      (∑ y ∈ E, intermediateFieldInProof_8 r κ (fun k l => (y k l : ℝ)) / (2 * R ^ 2)) / E.card ≤
        Real.log E.card - κ * ∑ l, Real.log (R * sd r 2 l * Real.sqrt (2 * Real.pi)) +
          Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) + 2 := by
  classical
  set n : ℕ := (r + 1) * κ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  have hd1Impl : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR : (n : ℝ) = ((r : ℝ) + 1) * κ := by rw [hn]; push_cast; ring
  set σ : Fin (r + 1) → ℝ := fun l => R * sd r 2 l * Real.sqrt (2 * Real.pi) with hRoots_5
  have hOrderOfIdentity : ∀ l, 14 * (n : ℝ) ≤ σ l := hσ
  have hCastLERefl : ∀ l, 14 ≤ σ l := fun l => by linarith [hOrderOfIdentity l]
  set P : ℝ := ∏ l, (σ l - 1) with hP
  have hPosOfMulPosRightIdentity : 0 < P := Finset.prod_pos fun l _ => by linarith [hCastLERefl l]
  have hLtOfLtOfLeIdentity_5 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  obtain ⟨t, ht⟩ := sqrtLeExp_4 (r := r) hR (fun l => by linarith [hCastLERefl l])
    (δ := P / (4 * κ)) (by positivity)
  set A := ∑ y ∈ t, Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * R ^ 2)) with hA
  set B := ∑ y ∈ t, Real.exp (-matrixInProof_56 r (fun l => (y l : ℝ)) / (2 * (Real.sqrt 2 * R) ^ 2)) with hB
  set T := Fintype.piFinset (fun _ : Fin κ => t) with hT
  set q : (Fin κ → Fin (r + 1) → ℤ) → ℝ := fun Y => intermediateFieldInProof_8 r κ (fun k l => (Y k l : ℝ)) / (2 * R ^ 2)
    with hq
  have hq0Impl : ∀ Y, 0 ≤ q Y := fun Y => by
    have := intermediateFieldNonneg r κ (fun k l => (Y k l : ℝ)); positivity
  have hRangeEqInfinitePlace_2 : ∑ Y ∈ T, Real.exp (-q Y) = A ^ κ := by
    rw [← rangeIdentity_35]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [hq, neg_div]
  have hRangeEqInfinitePlace : ∑ Y ∈ T, Real.exp (-q Y / 2) = B ^ κ := by
    rw [← rangeIdentity_35]
    refine Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [hq]; ring
  have hPowEqPowSucc_7 : 3 / 4 * P ^ κ ≤ A ^ κ := by
    have hPowEqLeCeil_7 : P * (1 + -(1 / (4 * κ))) ≤ A := by
      have : P * (1 + -(1 / (4 * κ))) = P - P / (4 * κ) := by field_simp; ring
      rw [this]; linarith
    have hb := one_add_mul_le_pow (a := -(1 / (4 * (κ : ℝ))))
      (by have : 1 / (4 * (κ : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith) κ
    have hk : (1 : ℝ) + κ * -(1 / (4 * κ)) = 3 / 4 := by field_simp; ring
    rw [hk] at hb
    have h0 : 0 ≤ P * (1 + -(1 / (4 * κ))) := by
      have : 1 / (4 * (κ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc 3 / 4 * P ^ κ ≤ (1 + -(1 / (4 * κ))) ^ κ * P ^ κ :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (P * (1 + -(1 / (4 * κ)))) ^ κ := by rw [mul_pow]; ring
      _ ≤ A ^ κ := pow_le_pow_left₀ h0 hPowEqLeCeil_7 κ
  have hPowEqBy_470 : B ^ κ ≤ (9 / 5 : ℝ) ^ n * P ^ κ := by
    have hBle := expLeSqrt (r := r) (by positivity : 0 < Real.sqrt 2 * R) t
    have hfac : ∀ l, Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1 ≤
        9 / 5 * (σ l - 1) := fun l => by
      have hs2Impl : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hAddBound_26 : 0 ≤ σ l := by linarith [hCastLERefl l]
      have : Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) = Real.sqrt 2 * σ l := by
        simp only [hRoots_5]; ring
      rw [this]; nlinarith [hCastLERefl l]
    have hprodImpl : ∏ l, (Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1) ≤
        (9 / 5 : ℝ) ^ (r + 1) * P := by
      calc ∏ l, (Real.sqrt 2 * R * sd r 2 l * Real.sqrt (2 * Real.pi) + 1)
          ≤ ∏ l : Fin (r + 1), (9 / 5 * (σ l - 1)) :=
            Finset.prod_le_prod₀ (fun l _ => by
              have := valuePos_192 l; positivity) (fun l _ => hfac l)
        _ = (9 / 5 : ℝ) ^ (r + 1) * P := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    calc B ^ κ ≤ ((9 / 5 : ℝ) ^ (r + 1) * P) ^ κ := pow_le_pow_left₀ hB0 (hBle.trans hprodImpl) κ
      _ = (9 / 5 : ℝ) ^ n * P ^ κ := by rw [mul_pow, ← pow_mul]
  have he2Impl : (9 / 5 : ℝ) * Real.exp (-2) ≤ 1 / 4 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2), h2]
    nlinarith
  have htail : ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-q Y) ≤ 1 / 4 * P ^ κ := by
    calc ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-q Y)
        ≤ ∑ Y ∈ T.filter (fun Y => ¬ q Y < 4 * (n : ℝ)), Real.exp (-2 * n) * Real.exp (-q Y / 2) := by
          refine Finset.sum_le_sum fun Y hY => ?_
          have hY' := (Finset.mem_filter.mp hY).2
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∑ Y ∈ T, Real.exp (-2 * n) * Real.exp (-q Y / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = Real.exp (-2 * n) * B ^ κ := by rw [← Finset.mul_sum, hRangeEqInfinitePlace]
      _ ≤ Real.exp (-2 * n) * ((9 / 5 : ℝ) ^ n * P ^ κ) :=
          mul_le_mul_of_nonneg_left hPowEqBy_470 (Real.exp_pos _).le
      _ = ((9 / 5 : ℝ) * Real.exp (-2)) ^ n * P ^ κ := by
          rw [mul_pow, show (-2 * (n : ℝ)) = n * (-2) by ring, Real.exp_nat_mul]; ring
      _ ≤ (1 / 4) ^ n * P ^ κ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he2Impl n) (by positivity)
      _ ≤ 1 / 4 * P ^ κ :=
          mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num)
            (by omega)) (by positivity)
  set U := T.filter (fun Y => q Y < 4 * (n : ℝ)) with hU
  have hW : P ^ κ / 2 ≤ ∑ Y ∈ U, Real.exp (-q Y) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not T (fun Y => q Y < 4 * (n : ℝ))
      (fun Y => Real.exp (-q Y))
    rw [hRangeEqInfinitePlace_2] at hsplit
    linarith
  have hWpos : 0 < ∑ Y ∈ U, Real.exp (-q Y) := lt_of_lt_of_le (by positivity) hW
  have hM : (((4 * n : ℕ)) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  obtain ⟨E, hSupportSupLeMul, hAevalDistinct_2, spanUniv_33⟩ := cardLeLog_3 U q (4 * n) (by omega) (fun Y _ => hq0Impl Y)
    (fun Y hY => by rw [hM]; exact (Finset.mem_filter.mp hY).2) hWpos
  refine ⟨E, hAevalDistinct_2, fun Y hY => ?_, ?_⟩
  · have h := (Finset.mem_filter.mp (hSupportSupLeMul hY)).2
    simp only [hq] at h
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  ·
    have hLogEqLeTrans_2 : κ * ∑ l, Real.log (σ l) - 1 / 7 - Real.log 2 ≤
        Real.log (∑ Y ∈ U, Real.exp (-q Y)) := by
      have h1 : Real.log (P ^ κ / 2) ≤ Real.log (∑ Y ∈ U, Real.exp (-q Y)) :=
        Real.log_le_log (by positivity) hW
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
        hP, Real.log_prod (fun l _ => by linarith [hCastLERefl l])] at h1
      have h2 : ∑ l, (Real.log (σ l) - 2 / σ l) ≤ ∑ l, Real.log (σ l - 1) :=
        Finset.sum_le_sum fun l _ => logBound_482 (by linarith [hCastLERefl l])
      have h3 : (κ : ℝ) * ∑ l : Fin (r + 1), 2 / σ l ≤ 1 / 7 := by
        have h4 : ∑ l : Fin (r + 1), 2 / σ l ≤ ∑ _l : Fin (r + 1), 2 / (14 * (n : ℝ)) :=
          Finset.sum_le_sum fun l _ =>
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (hOrderOfIdentity l)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
        have h5 : (κ : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 / (14 * (n : ℝ)))) = 1 / 7 := by
          rw [hnR]; push_cast; field_simp; ring
        calc (κ : ℝ) * ∑ l : Fin (r + 1), 2 / σ l
            ≤ (κ : ℝ) * (((r + 1 : ℕ) : ℝ) * (2 / (14 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left h4 hLtOfLtOfLeIdentity_5.le
          _ = 1 / 7 := h5
      rw [Finset.sum_sub_distrib] at h2
      nlinarith
    have hl2Impl := Real.log_two_lt_d9
    rw [hM] at spanUniv_33
    have : Real.log (4 * (n : ℝ)) = Real.log (4 * (((r + 1) * κ : ℕ) : ℝ)) := rfl
    simp only [hRoots_5] at hLogEqLeTrans_2
    linarith

end ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData
