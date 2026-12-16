module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma existsEqOneOrSelfOfDvdDvdOfModEqZero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, CorollariesCondition_3 p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, h8Impl⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, h8Impl, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, h8Impl, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma algebraMapDistinct {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma powNeJInv {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (jInv W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have hEvalIdentity_2 : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have hNeInProof : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← hEvalIdentity_2]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => hNeInProof (by rw [h, sub_self]), ?_⟩
  rw [← hEvalIdentity_2, jInv, map_div₀, map_pow]
  field_simp

private lemma rIdentity_21 {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def arithmeticInProof_50 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma corollariesEqArithmetic : corollariesInProof_4 = arithmeticInProof_50 160 := rfl

private lemma unfoldPowLePowRightLe_4 (k : ℕ) (hk : 3 ≤ k) : 20 ≤ arithmeticInProof_50 k := by
  unfold arithmeticInProof_50
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma pBound_11 {p : ℕ} (h : corollariesInProof_4 ≤ p) : 20 ≤ p := by
  rw [corollariesEqArithmetic] at h
  have := unfoldPowLePowRightLe_4 160 (by norm_num)
  omega

private lemma logBound_654 {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have expInProof_148 : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma zModIdentity_133 (symplecticGroupInProof_18 : PrimeZModCondition_6) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (memComplSingletonIff : 20 ≤ p)
    (placeInProof_30 : CorollariesCondition_3 p n s k) (hκ : ZMODIsCoprimeCondition n κ) (hρ : SubringZModCondition ρ) (τ : ℍ) :
    zMod_13 ρ (-1) (expInProof_4 κ τ) = expInProof_4 κ τ := by
  have hk : Even k := by
    rcases placeInProof_30.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (symplecticGroupInProof_18 p n s k κ ρ memComplSingletonIff placeInProof_30 hκ hρ).1 (-1) τ
  have hmapImpl : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have hLe_65 : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [hmapImpl, ModularForm.SL_slash_apply] at h
  have hsmImpl : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [hsmImpl, hden] at h
  have hpowImpl : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [hpowImpl, mul_one] at h
  have hlinImpl : zMod_13 ρ (-1) (dualInProof κ s τ) x =
      zMod_13 ρ (-1) (expInProof_4 κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [zMod_13, dualInProof, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlinImpl, dualInProof] at h
  exact (mul_right_cancel₀ hLe_65 h).symm

theorem primeInProof_20 : CorollariesCondition_310 := by
  intro signThresholdEffective_3 finrankInProof_25 symplecticGroupInProof_18 hTypeInProof_20 sigmaInProof_5 hclosedInProof onePointData argumentInProof_10 hValueNonneg_34 hCompInProof_8 cardFinset_2 trivSqZeroExt_11 F _ _ W p T hΔ hp hFieldTermLeMul
    hd hordImpl hnot permInProof_11
  have : Fact p.Prime := ⟨hp⟩
  have memComplSingletonIff : 20 ≤ p := pBound_11 hFieldTermLeMul
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, placeInProof_30, hk⟩ := existsEqOneOrSelfOfDvdDvdOfModEqZero p hp h5
  have hn := placeInProof_30.1
  obtain ⟨κ, hκ⟩ := signThresholdEffective_3 n hn
  obtain ⟨ρ, hρ⟩ := finrankInProof_25 p h5
  have hPdimT : AddOrderOfAddSubgroupCondition W p T := ⟨hordImpl, hnot, permInProof_11⟩
  obtain ⟨x, y, hxy⟩ := sigmaInProof_5 F W p T hΔ hp h5 hPdimT
  rcases hclosedInProof F W p n s k κ ρ T hΔ hFieldTermLeMul placeInProof_30 hκ hρ hPdimT with hθ | hzeroImpl
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ ModularFormCondition (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (jInv W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = matrixModularForm τ a + matrixModularForm τ b ∧ φ y = matrixModularForm τ a * matrixModularForm τ b ∧
      zMod_28 ρ J (expInProof_4 κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := algebraMapDistinct φ
    obtain ⟨hNeInProof, hj⟩ := powNeJInv W φ hΔ
    obtain ⟨τ, μ, hfd, hmodImpl, -, differentiableOnEqExp⟩ := hTypeInProof_20 (φ W.c₄) (φ W.c₆) hNeInProof
    have discriminantInProof_6 : ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact hmodImpl
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, hbJImpl, hra, depGt_2, hs0⟩ := hzeroImpl ι τ μ discriminantInProof_6
    refine ⟨τ, μ, J, a, b, c, hfd, hmodImpl, by rw [hj]; exact differentiableOnEqExp, hc, ha, hb, haJ, hbJImpl, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, depGt_2]
    · rw [← hι, hxy.2, map_mul, hra, depGt_2]
  apply trivSqZeroExt_11 F W p T x y hΔ hp hFieldTermLeMul hPdimT hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, hmodImpl, -, hc, ha, hb, haJ, hbJImpl, hsx, hsy, hs0⟩ := place φ
    exact onePointData p n s k κ ρ J a b c F W φ τ μ x y w hFieldTermLeMul placeInProof_30 hκ hρ hΔ hc ha hb haJ hbJImpl hmodImpl hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact argumentInProof_10 F W p T x y w hΔ hp memComplSingletonIff hd hPdimT hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, hmodImpl, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨hNeInProof, hj⟩ := powNeJInv W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases rIdentity_21 hr with rfl | rfl
    · exact cardFinset_2 p τ _ _ μ _ h5 hfd hmodImpl hNeInProof ha
    · exact cardFinset_2 p τ _ _ μ _ h5 hfd hmodImpl hNeInProof hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, hmodImpl, differentiableOnEqExp, hc, ha, hb, haJ, hbJImpl, hsx, hsy, hs0⟩ := place φ
    obtain ⟨hNeInProof, hj⟩ := powNeJInv W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨matrixModularForm τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : matrixModularForm τ a = matrixModularForm τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [matrixModularForm, ha0]
        rw [hl, hj]
        exact hCompInProof_8 p τ _ _ μ h5 hfd hmodImpl hNeInProof
      by_cases hb0Impl : b 0 = 0
      · refine ⟨matrixModularForm τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : matrixModularForm τ b = matrixModularForm τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [matrixModularForm, hb0Impl]
        rw [hl, hj]
        exact hCompInProof_8 p τ _ _ μ h5 hfd hmodImpl hNeInProof
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (hValueNonneg_34 p n κ ρ J a b c τ hFieldTermLeMul hn hκ hρ hneg
        (zModIdentity_133 symplecticGroupInProof_18 p n s k κ ρ memComplSingletonIff placeInProof_30 hκ hρ τ) hc ha hb haJ hbJImpl ha0 hb0Impl hfd hy)
    · left
      push Not at hy
      have := logBound_654 memComplSingletonIff
      linarith

end Corollaries
