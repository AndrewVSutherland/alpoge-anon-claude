module
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog3
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem coreEqSpan_3 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ m : ℕ}
    (a : ℕ → ℝ → ℝ≥0) (ha : MeasurableCondition n a) (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun o α => E α o) (c : ℝ≥0) :
    (w.core P).evalEqZero_2 (c • boxSum Finset.univ fun k : Fin κ =>
        ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o)) =
      c • boxSum Finset.univ fun α : matrixInProof_2 κ m => w.coneImpl P n a (E α) := by
  classical
  rw [Core.isometryDistEqEq]
  congr 1
  have hHyx := evalAddMonoidHomZMod hE
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (cardZModGt hE) (x := fun α => spanRange (w.sys P h7) n a (E α))
    fun α => ⟨(ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h7) ha).isCentered _ (hHyx α), (ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h7) ha).eqv.aevalEqU (hHyx α)⟩
  simp only [PairMemDomUpperData.coneImpl, h7, ↓reduceDIte]
  rw [← Core.spanIdentity_10]
  congr 1
  rw [SmulBoxMatrixInfixlData.spanIdentity_15 hK (w := fun α : matrixInProof_2 κ m => spanRange (w.sys P h7) n a (E α)) hmem]
  rfl

private theorem logBound_240 {G e Λ T N : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (he : 0 < e) (he1 : e ≤ 1) (hN1 : 1 ≤ N)
    (cardInProof_125 : N ≤ T) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) *
      Real.log (2 * (N * (G + 2)) / e)) / e ^ 3 ≤ Λ := by
  set X := G / e with hX
  have hG : 100 ≤ G := hT.trans hIndepGt
  have hGX : G ≤ X := by rw [hX, le_div_iff₀ he]; nlinarith
  have hPowLtPowIffRight : 100 ≤ X := hG.trans hGX
  have hinv : 1 / e ≤ X := by rw [hX]; exact div_le_div_of_nonneg_right (by linarith) he.le
  have hNX : N ≤ X := cardInProof_125.trans (hIndepGt.trans hGX)
  have inlInr : 0 ≤ N := by linarith
  set S := N * (G + 2) with hS
  have hS0 : 0 ≤ S := by positivity
  have hPowerSeries : S ≤ 2 * X ^ 2 := by
    have : G + 2 ≤ 2 * X := by linarith
    calc S ≤ X * (2 * X) := mul_le_mul hNX this (by linarith) (by linarith)
      _ = 2 * X ^ 2 := by ring
  have hPowEqLeRfl : 2 * S / e ≤ 4 * X ^ 3 := by
    rw [div_eq_mul_one_div]
    calc 2 * S * (1 / e) ≤ (4 * X ^ 2) * X :=
          mul_le_mul (by linarith) hinv (by positivity) (by positivity)
      _ = 4 * X ^ 3 := by ring
  have hL : Real.log (2 * S / e) ≤ 4 * X ^ 3 := by
    rcases (div_nonneg (by linarith : (0:ℝ) ≤ 2 * S) he.le).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · have := Real.log_le_sub_one_of_pos hpos; linarith
  have hNS : 0 ≤ 2000 * N * S := by positivity
  have hHt : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * X ^ 6 := by
    have h1 : N * G ≤ X * X := mul_le_mul hNX hGX (by linarith) (by linarith)
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * N * S * (4 * X ^ 3) :=
      mul_le_mul_of_nonneg_left hL hNS
    have h3 : 2000 * N * S * (4 * X ^ 3) ≤ 2000 * X * (2 * X ^ 2) * (4 * X ^ 3) := by
      have : N * S ≤ X * (2 * X ^ 2) := mul_le_mul hNX hPowerSeries hS0 (by linarith)
      nlinarith [pow_pos (show (0:ℝ) < X by linarith) 3]
    have hX1 : 1 ≤ X := by linarith
    have : X * X ≤ X ^ 6 := by
      calc X * X = X ^ 2 := by ring
        _ ≤ X ^ 6 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith
  have hA : 8 * S * N ^ 3 ≤ 16 * X ^ 5 := by
    have hPowBound_4 : N ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ inlInr hNX 3
    calc 8 * S * N ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
          mul_le_mul (by linarith) hPowBound_4 (by positivity) (by positivity)
      _ = 16 * X ^ 5 := by ring
  have hA0Impl : 0 ≤ 8 * S * N ^ 3 := by positivity
  have hprodImpl : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤ 16 * X ^ 5 * (16001 * X ^ 6) :=
    (mul_le_mul_of_nonneg_left hHt hA0Impl).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have hExpIdentity_2 : 0 < e ^ 3 := by positivity
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 16 * X ^ 5 * (16001 * X ^ 6) / e ^ 3 := div_le_div_of_nonneg_right hprodImpl hExpIdentity_2.le
    _ = 16 * X ^ 5 * (16001 * X ^ 6) * (1 / e) ^ 3 := by field_simp
    _ ≤ 16 * X ^ 5 * (16001 * X ^ 6) * X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by positivity)
    _ = 256016 * X ^ 14 := by ring
    _ ≤ X ^ 6 * X ^ 14 := by
        have : (256016 : ℝ) ≤ X ^ 6 := by
          calc (256016 : ℝ) ≤ 100 ^ 6 := by norm_num
            _ ≤ X ^ 6 := pow_le_pow_left₀ (by norm_num) hPowLtPowIffRight 6
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ 20 := by ring
    _ ≤ Λ := hΛ

theorem existsNeZeroSubmodule_5 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.AtTopMeasureCondition sc (Q i) a)
      (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q), IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)),
        SubmoduleCondition_2 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.reduceFiltration P ((FamImpl.smul ((5 * m : ℕ) : ℝ≥0)
            (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y B))
          ((w.core P).evalEqZero_2 (((5 * m : ℕ) : ℝ≥0) • boxSum Finset.univ fun k : Fin κ =>
            ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n (fun _ : Fin (m + 1) => a) (fun o i => E (k, i) o))) ≤
          ResidueFamilyEstimates.oneInProof sc 3 := by
  classical
  refine ⟨6, ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowBound_3 κ m hm hκ Q _ a J B hB
  have ha : MeasurableCondition sc.n a := (J 0).of_applyInProof
  have hCells : ∀ α : matrixInProof_2 κ m, IsUniformLocal fun o => B o α := (iffCardSubmoduleIndep.mp hB).1
  set x : matrixInProof_2 κ m → w.A.M.F := fun α => (J α.2).Y (fun o => B o α) with hxdef
  set N : ℕ := Fintype.card (matrixInProof_2 κ m) + 1 with hXIdentity_2
  have hLogBound : (N : ℝ) ≤ 2 * Θ ^ 2 := by
    have hc : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    rw [hXIdentity_2]; push_cast; rw [hc]; nlinarith
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have hValueNonneg_40 : sc.e ≤ (sc.T ^ 6)⁻¹ := hMaxEqBy_2.logBound.1.1
  have hT0Impl : 0 < sc.T := by linarith
  have hPowEqBy_221 : sc.T ^ 6 * sc.e ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hValueNonneg_40 (by positivity : (0:ℝ) ≤ sc.T ^ 6)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hPowEqPowLePowRight_13 : 2 * Θ ^ 2 ≤ Θ ^ 6 := by
    have h4 : (2 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 4]
    nlinarith [sq_nonneg Θ]
  have cardInProof_125 : (N : ℝ) ≤ sc.T := hLogBound.trans (hPowEqPowLePowRight_13.trans hPowBound_3)
  have hN1 : (1 : ℝ) ≤ N := by rw [hXIdentity_2]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ Fintype.card (matrixInProof_2 κ m))]
  have he1 : sc.e ≤ 1 := by
    have : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hMulLeMulOfNonnegLeftIdentity_20 : sc.T ^ 2 * sc.e ≤ 1 := by
    have : sc.T ^ 2 ≤ sc.T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, hOrderOfEqP⟩ := w.spanGtDist Finset.univ (N := N) (by rw [Finset.card_univ]; omega) (by omega)
    x (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e) (S := N * (sc.G + 2))
    (fun α _ => (J α.2).mean _ (hCells α)) (fun α _ => (J α.2).approx _ (hCells α)) (fun _ _ => le_rfl)
    (by linarith) (by linarith) hep he1 hep rfl (logBound_240 hT hIndepGt hep he1 hN1 cardInProof_125 sc.hPowBound)
  simp only [one_smul] at hOrderOfEqP
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.univ : Finset (matrixInProof_2 κ m)) (fun _ => sc.e)
    (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm fun o => B o α) →
      dist (w.A.reduceFiltration P (x α)) (w.coneImpl P sc.n a E) ≤ sc.e)
    fun α _ => (J α.2).names _ (hCells α)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hCardEqStep
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = N - 1 := by rw [hXIdentity_2]; push_cast; ring
  have hSmoothHypersurfacesEqIdx : (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e + sc.e ≤ 1 / 8 := by
    rw [hcard]
    have : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right cardInProof_125 hep.le
    have h2 : sc.T * sc.e ≤ 1 / 100 := by
      have : sc.T * sc.e * 100 ≤ sc.T * sc.e * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
      nlinarith
    nlinarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hCardEqStep hOrderOfEqP) hSmoothHypersurfacesEqIdx ?_
  rintro P _ ⟨hn, hm'⟩ h7 E hE
  have hHyx : ∀ α, IsUniformLocal (E α) := evalAddMonoidHomZMod hE.1
  rw [coreEqSpan_3 w P h7 sc.n a ha E hE.1]
  show dist (w.A.reduceFiltration P (((5 * m : ℕ) : ℝ≥0) • boxSum Finset.univ fun α => x α)) _ ≤ _
  rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]
  have hsum : dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => x α))
      (boxSum Finset.univ fun α : matrixInProof_2 κ m => w.coneImpl P sc.n a (E α)) ≤ 21 * N * sc.e := by
    calc _ ≤ dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => x α)) (boxSum Finset.univ fun α => w.A.reduceFiltration P (x α)) +
          dist (boxSum Finset.univ fun α => w.A.reduceFiltration P (x α))
            (boxSum Finset.univ fun α : matrixInProof_2 κ m => w.coneImpl P sc.n a (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * sc.e + sc.e) + ∑ α : matrixInProof_2 κ m, dist (w.A.reduceFiltration P (x α)) (w.coneImpl P sc.n a (E α)) :=
          add_le_add hm' (distBound_7 _ _ _)
      _ ≤ (20 * N * sc.e + sc.e) + ∑ _α : matrixInProof_2 κ m, sc.e := by
          gcongr with α
          exact hn α (Finset.mem_univ _) (E α) ⟨hHyx α, hE.2 α⟩
      _ = 21 * N * sc.e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hc : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have hPowEqLeTrans : 210 * Θ ^ 3 ≤ Θ ^ 6 := by
    have : (210 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hΘ 3]
    nlinarith [pow_pos (show (0:ℝ) < Θ by linarith) 3]
  have hfin : (((5 * m : ℕ) : ℝ≥0) : ℝ) * dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => x α))
      (boxSum Finset.univ fun α : matrixInProof_2 κ m => w.coneImpl P sc.n a (E α)) ≤ sc.T * sc.e := by
    calc _ ≤ (5 * Θ) * (21 * N * sc.e) := mul_le_mul hc hsum dist_nonneg (by linarith)
      _ ≤ (5 * Θ) * (21 * (2 * Θ ^ 2) * sc.e) := by gcongr
      _ = 210 * Θ ^ 3 * sc.e := by ring
      _ ≤ Θ ^ 6 * sc.e := mul_le_mul_of_nonneg_right hPowEqLeTrans hep.le
      _ ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hPowBound_3 hep.le
  refine hfin.trans ?_
  have powLePowIffRightOfLtOne : sc.T * sc.e ≤ sc.T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hT0Impl]
    nlinarith
  unfold ResidueFamilyEstimates.oneInProof
  refine powLePowIffRightOfLtOne.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2
