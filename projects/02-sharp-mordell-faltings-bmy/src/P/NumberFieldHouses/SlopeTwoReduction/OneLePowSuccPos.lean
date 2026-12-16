import P.NumberFieldHouses.SlopeTwoReduction.IsWeightedHomogeneousShift

open scoped BigOperators
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial ModelAlgIccCondition

theorem oneLePowSuccPos : ModelAlgIccCondition := by
  intro r T k f hT hk
  obtain ⟨M, hMatrixDistinct⟩ : ∃ M, (r + 1) ^ 3 = M := ⟨_, rfl⟩
  have hM : 1 ≤ M := hMatrixDistinct ▸ Nat.one_le_pow _ _ (Nat.succ_pos r)
  have hsdImpl : symbolInProof r = 8 * M := by rw [← hMatrixDistinct]; rfl
  have hN : 50 * (T * symbolInProof r) ≤ k := by rw [← mul_assoc]; exact hk
  rw [hsdImpl] at hk
  have hMulIdentity_453 : 400 * (T * M) ≤ k := by linarith
  have symplecticGroupInProof_18 : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have hKLtM : 400 * M ≤ k := by linarith
  have wall : ∀ (g : FrameTopSideSideData r) (i : Fin 5), 0 < g.expBound i ∧ g.expBound i ≤ 41 * M := fun g i => by
    rw [← hMatrixDistinct]; exact expBoundPos_2 g i
  have canonicalHeights_41 : ∀ s, f.inlInProof_13 s ≤ 41 * M := fun s => by rw [← hMatrixDistinct]; exact inlLePow f s
  have mulBoundInProof_3 : f.e ≤ M := by rw [← hMatrixDistinct]; exact (oneLePow_19 f).2
  have realInProof_132 : f.k ≤ M := by rw [← hMatrixDistinct]; exact powBoundInProof_543 f
  have w2Impl := wall f 2
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := totalDegreeLeIsWeightedHomogeneous f
  obtain ⟨s1, s2, s3Impl⟩ := totalDegreeLeIsWeightedHomogeneous_3 f
  obtain ⟨t1, t2, t3Impl⟩ := topBound_12 f
  obtain ⟨y1Impl, y2, hRLeY⟩ := sizeZModBound f 0
  obtain ⟨E1Impl, E2, E3⟩ := sizeZModBound f 1
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := sizeZModBound f 2
  have hShiftIdentity_4 : (if f.shift then 8 else 1) ≤ 8 := by split_ifs <;> norm_num
  have hkkImpl : 400 * (T * M) * (400 * (T * M)) ≤ k * k := Nat.mul_le_mul hMulIdentity_453 hMulIdentity_453
  have hMulEqMulLeMulLeft_4 : T * M * M ≤ T * M * (T * M) := Nat.mul_le_mul_left (T * M) symplecticGroupInProof_18
  refine ⟨?_, ?_, ?_, fun s => ⟨(totalDegreeLeIsWeightedHomogeneous_2 f s).1, (totalDegreeLeIsWeightedHomogeneous_2 f s).2.2⟩, ?_⟩
  · rintro (l | ⟨g, i⟩)
    · exact ⟨Nat.one_pos, show 1 ≤ k by omega⟩
    · exact ⟨(wall g i).1, (wall g i).2.trans (by omega)⟩
  · refine ⟨f.e * (f.expBound 2 + if f.shift then 8 else 1), ?_, ?_, ?_, ?_⟩
    · unfold FrameTopSideSideData.hNeBoundedDegree
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegreeLeMul_3 (totalDegreeLeAdd_11 n1 t1) f.e).trans (by omega)
      · exact (totalDegreeLeAdd_11 (totalDegreeLeMul_3 y1Impl f.k)
          (totalDegreeLeMul_3 (totalDegreeLeAdd_11 E1Impl (totalDegreeLeAdd_11 u1 s1)) f.e)).trans (by omega)
    · intro a
      refine (coeffLeB _ a).trans ?_
      unfold FrameTopSideSideData.hNeBoundedDegree
      refine (supportBound_8 _ _).trans ?_
      have h1 := powBoundInProof_630 (mulBoundInProof_149 n2Impl t2) f.e
      have h2 := mulBoundInProof_149 (powBoundInProof_630 y2 f.k)
        (powBoundInProof_630 (mulBoundInProof_149 E2 (mulBoundInProof_149 primrecGtUnpair s2)) f.e)
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have h3 := powBoundInProof_785 (n := f.e) (k := k) (by omega)
      linarith
    · unfold FrameTopSideSideData.hNeBoundedDegree
      have hL := (toNNRealSubmodule.mul t3Impl).pow f.e
      have hR := (hRLeY.pow f.k).mul ((E3.mul (wittVector.mul s3Impl)).pow f.e)
      simp only [smul_eq_mul] at hL hR
      rw [expBoundIdentity_3] at hR
      exact hL.sub hR
    · have h1 : f.e * (f.expBound 2 + if f.shift then 8 else 1) ≤ M * (49 * M) :=
        Nat.mul_le_mul mulBoundInProof_3 (by omega)
      have h2 : 400 * M * (400 * M) ≤ k * k := Nat.mul_le_mul hKLtM hKLtM
      have h0 : 0 ≤ M * M := Nat.zero_le _
      rw [sq]
      linarith
  · have hlead : f.lead = f.mvPolynomialIdentity ^ 2 * f.sizeZMod 2 ^ f.e * f.top ^ (f.e - 1) := rfl
    have hw := (leadIsWeightedHomogeneous f).pow T
    rw [hlead] at hw ⊢
    have hd := totalDegreeLeAdd_11 (totalDegreeLeAdd_11 (totalDegreeLeMul_3 u1 2)
      (totalDegreeLeMul_3 n1 f.e)) (totalDegreeLeMul_3 t1 (f.e - 1))
    have hc := mulBoundInProof_149 (mulBoundInProof_149 (powBoundInProof_630 primrecGtUnpair 2) (powBoundInProof_630 n2Impl f.e))
      (powBoundInProof_630 t2 (f.e - 1))
    simp only [one_pow, one_mul] at hc
    have hc' := hc.trans (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (Nat.sub_le f.e 1))
    have hfw : f.inlInProof_13 2 ≤ 8 := hShiftIdentity_4
    have valuationInProof_86 : f.shiftExpBound ≤ 63 * (M * M) := by
      have h1 : f.e * f.expBound 2 ≤ M * (41 * M) := Nat.mul_le_mul mulBoundInProof_3 w2Impl.2
      have h2 : (f.e - 1) * f.inlInProof_13 2 ≤ M * 8 := Nat.mul_le_mul (by omega) hfw
      have h3 : 14 ≤ 14 * (M * M) := Nat.le_mul_of_pos_right 14 (Nat.mul_pos hM hM)
      have h4 : M * 8 ≤ 8 * (M * M) := by rw [mul_comm M 8]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left M hM)
      have h5 : (if f.shift then 14 else 0) ≤ 14 := by split_ifs <;> norm_num
      have hdefImpl : f.shiftExpBound = (if f.shift then 14 else 0) + f.e * f.expBound 2 + (f.e - 1) * f.inlInProof_13 2 := rfl
      rw [hdefImpl]
      linarith
    refine ⟨(totalDegreeLeMul_3 hd T).trans ?_, fun a => (coeffLeB _ a).trans ?_, ?_, ?_⟩
    · have h1 : 2 * 1 + f.e * 1 + (f.e - 1) * 2 ≤ 5 * M := by omega
      have h2 := Nat.mul_le_mul_left T h1
      linarith
    · refine (powBoundInProof_630 hc' T).trans ?_
      rw [← pow_mul]
      have h1 := Nat.mul_le_mul_right T mulBoundInProof_3
      exact powBoundInProof_84 (n := f.e * T) (k := k) (by linarith)
    · simpa only [smul_eq_mul] using hw
    · have h1 := Nat.mul_le_mul_left T valuationInProof_86
      have h0 : 0 ≤ T * M * (T * M) := Nat.zero_le _
      rw [sq]
      linarith
  · intro ψ
    have hψ : ∀ s, (ψ s : ℕ) ≤ T * symbolInProof r := fun s => Nat.lt_succ_iff.mp (ψ s).isLt
    have hS : ∑ s, (ψ s : ℕ) ≤ 6 * (T * symbolInProof r) := by
      calc ∑ s, (ψ s : ℕ) ≤ ∑ _s : Fin 6, T * symbolInProof r := Finset.sum_le_sum fun s _ => hψ s
        _ = 6 * (T * symbolInProof r) := by simp
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, fun a => (coeffLeB _ a).trans ?_, ?_, ?_⟩
    · calc ∑ s, (f.natDegreeIdentity s ^ (ψ s : ℕ)).totalDegree ≤ ∑ s, (ψ s : ℕ) * 2 :=
            Finset.sum_le_sum fun s _ => totalDegreeLeMul_3 (totalDegreeLeIsWeightedHomogeneous_2 f s).1 _
        _ = 2 * ∑ s, (ψ s : ℕ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
        _ ≤ k := by linarith
    · refine (prodBound_4 _ _).trans ?_
      calc ∏ s, l1InProof (f.natDegreeIdentity s ^ (ψ s : ℕ)) ≤ ∏ s, (3 : ℤ) ^ (ψ s : ℕ) :=
            Finset.prod_le_prod₀ (fun s _ => valueNonneg_74 _) fun s _ => powBoundInProof_630 (totalDegreeLeIsWeightedHomogeneous_2 f s).2.1 _
        _ = 3 ^ ∑ s, (ψ s : ℕ) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ k := powBoundInProof_84 (by linarith)
    · have h := IsWeightedHomogeneous.prod Finset.univ (fun s => f.natDegreeIdentity s ^ (ψ s : ℕ))
        (fun s => (ψ s : ℕ) • f.inlInProof_13 s) fun s _ => (totalDegreeLeIsWeightedHomogeneous_2 f s).2.2.pow _
      simpa only [smul_eq_mul] using h
    · calc ∑ s, (ψ s : ℕ) * f.inlInProof_13 s ≤ ∑ s, (ψ s : ℕ) * (41 * M) :=
            Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (canonicalHeights_41 s)
        _ = (∑ s, (ψ s : ℕ)) * (41 * M) := (Finset.sum_mul _ _ _).symm
        _ ≤ k ^ 2 := by
            have h1 := Nat.mul_le_mul_right (41 * M) hS
            have h2 := Nat.mul_le_mul hN hKLtM
            have h0 : 0 ≤ T * symbolInProof r * M := Nat.zero_le _
            rw [sq]
            linarith

end Arithmetic.Flat.SlopeTwoReduction
