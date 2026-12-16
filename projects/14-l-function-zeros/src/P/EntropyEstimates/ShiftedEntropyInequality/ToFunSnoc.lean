module
public import P.EntropyEstimates.ShiftedEntropyInequality.SummableGtExp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData

def subInProof_6 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem expIdentity_274 (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem summableGtExp_28 (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [expIdentity_274 d c s _ hd hs]
  exact summableGtExp_8 (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def toFunSnoc (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem castSuccIdentity_17 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    subInProof_6 M s (toFunSnoc m (a, b)) =
      subInProof_6 (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have mulLeAdd : ∀ i : Fin m,
      (M *ᵥ fun l => ((toFunSnoc m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [toFunSnoc, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((toFunSnoc m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [toFunSnoc, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold subInProof_6
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [mulLeAdd]
  ring_nf

theorem summableLeSqrt {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (subInProof_6 M s) ∧
      ∑' z, subInProof_6 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, subInProof_6 M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, subInProof_6 M s z = 1 := fun z => by simp [subInProof_6]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', hNormIdentity, hLowIdentity_3⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have hLogBound_36 : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => summableGtExp_28 d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have realInProof_55 : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (hLogBound_36 a).2).2; linarith
    have hIdxEqLeDef : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (hLogBound_36 a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ subInProof_6 M' s a := fun a => (Real.exp_pos _).le
    have listHeightLog : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => subInProof_6 M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (listHeightLog _ _)
    have hSLeUniv : ∀ a, Summable fun b => F (a, b) := fun a => (hLogBound_36 a).1.mul_left (subInProof_6 M' s a)
    have hSumIdentity_67 : ∀ a, ∑' b, F (a, b) = subInProof_6 M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := subInProof_6 M' s a)
    have hMvPolynomialEval : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨hSLeUniv, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [hSumIdentity_67]; exact mul_nonneg (hg0 a) (tsum_nonneg (listHeightLog a))
      · rw [hSumIdentity_67]; exact mul_le_mul_of_nonneg_left (realInProof_55 a) (hg0 a)
    have hcomp : subInProof_6 M s ∘ toFunSnoc m = F := funext fun p => castSuccIdentity_17 M hM s p.1 p.2
    have hsum : Summable (subInProof_6 M s) := by
      rw [← (toFunSnoc m).summable_iff, hcomp]; exact hMvPolynomialEval
    have hPrimesLog : ∑' z, subInProof_6 M s z = ∑' a, subInProof_6 M' s a * ∑' b, h a b := by
      rw [← (toFunSnoc m).tsum_eq]
      change ∑' p, (subInProof_6 M s ∘ toFunSnoc m) p = _
      rw [hcomp, hMvPolynomialEval.tsum_prod' hSLeUniv]
      exact tsum_congr hSumIdentity_67
    have hGH : Summable fun a => subInProof_6 M' s a * ∑' b, h a b := by
      simpa only [hSumIdentity_67] using ((summable_prod_of_nonneg hF0).mp hMvPolynomialEval).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [hPrimesLog, Fin.prod_univ_castSucc]
      calc ∑' a, subInProof_6 M' s a * ∑' b, h a b ≤ ∑' a, subInProof_6 M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (realInProof_55 a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, subInProof_6 M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right hNormIdentity (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [hPrimesLog, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, subInProof_6 M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (hLowIdentity_3 fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, subInProof_6 M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, subInProof_6 M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hIdxEqLeDef a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem sumLeSqrt {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, subInProof_6 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, hupImpl, -⟩ := summableLeSqrt hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans hupImpl

theorem sqrtLeSum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, subInProof_6 M s z + δ := by
  obtain ⟨hsum, -, hlowImpl⟩ := summableLeSqrt hs M hM hd
  have hlt : ∑' z, subInProof_6 M s z - δ < ∑' z, subInProof_6 M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, subInProof_6 M s z - δ < ∑ z ∈ t, subInProof_6 M s z := ht
  exact ⟨t, by have := hlowImpl h1; linarith⟩

end ArtinLSeries.Filter.SpaceMvPolynomialIsCoveringMapOnData
