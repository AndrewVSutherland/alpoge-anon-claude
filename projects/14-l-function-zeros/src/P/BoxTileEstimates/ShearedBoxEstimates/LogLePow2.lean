module

public import P.BoxTileEstimates.ShearedBoxEstimates.RangeBound
public import P.GaloisPrimeEstimates.ParameterInequalities.CardGtInjOn

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.LastCasesLastTheory

open ZeroFreeHalfPlane ArtinLSeries.BoxTileEstimates

theorem logNeZMod (ω : TotalDegreeRegularCondition) {k : ℕ} (ν : Fin k → ℤ) (injectiveInProof_270 : Function.Injective ν) {H : ℝ} (expInProof_149 : 1 ≤ H)
    (realInProof_57 : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (realInProof_43 : (|s| : ℝ) ≤ H) (zMod_271 : ∀ u, s ≠ ν u) (v : ℤ)
    (hvImpl : v = 0 ∨ v = 1) (hVDistinct : ∀ u, ν u ≠ v) (hsvImpl : s ≠ v) :
    ω.EvalGtNcardCondition (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have hLogNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.hValuePos_5
  have hInjectiveEqBy_33 : Function.Injective (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3, ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4] at hab
        exact absurd hab.symm (hVDistinct b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3, ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4] at hab
        exact absurd hab (hVDistinct a)
      | cast b =>
        simp only [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4] at hab
        rw [injectiveInProof_270 hab]
  have hs : ∀ u : Fin (k + 1), s ≠ ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3]; exact hsvImpl
    | cast u => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4]; exact zMod_271 u
  have hsN : s ∉ Finset.univ.image (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have hNsubH : ∀ x ∈ Finset.univ.image (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_3]
      rcases hvImpl with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [ExistsFinSuccSumImageLeOfNonnegTheory.rangeBoundIdentity_4]; exact realInProof_57 u
  have hcard : (((Finset.univ.image (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (ExistsFinSuccSumImageLeOfNonnegTheory.rangeBound ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (cardGtInjOn ω expInProof_149 hNsubH hsN realInProof_43)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hLogNonneg) hΛ.le)
    fun P _ hP => ⟨fun a b hab => hInjectiveEqBy_33 ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem logLePow_3 {T σ' lo isUnitEqMul S a P X : ℝ} (hT : 100 ≤ T) (algebraMapInProof_146 : 0 ≤ σ') (hLoNonneg_2 : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : isUnitEqMul ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (varsX : σ' * T * T ^ 4 ≤ X ^ 3)
    (hValueNonneg_143 : 0 ≤ isUnitEqMul) (finsuppSingle_53 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * isUnitEqMul * (σ' * S + lo * a) ≤ P := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have b1Impl := mul_le_mul_of_nonneg_left hS algebraMapInProof_146
  have b2Impl := mul_le_mul_of_nonneg_left ha hLoNonneg_2
  have b3Impl := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have e5 : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have e6 : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have h6Impl := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [b1Impl, b2Impl, b3Impl, h5, e5, e6, h6Impl]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * isUnitEqMul)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * isUnitEqMul ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (finsuppSingle_53 _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have e4 : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have e6 : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have h6Impl := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [e4, e6, h5, h6Impl, varsX]

end ArtinLSeries.BoxTileEstimates.LastCasesLastTheory
