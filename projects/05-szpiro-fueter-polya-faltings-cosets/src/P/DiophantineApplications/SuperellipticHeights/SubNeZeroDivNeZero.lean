module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.DiophantineApplications.SuperellipticHeights.LogarithmicRadicalLeLogIdeal
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum2
public import P.DiophantineApplications.SuperellipticHeights.AevalEqIntermediateField

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem valuationLeOne_4 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem valuationLeWithZero_6 {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : ValuationCondition_10 S m z) {v : HeightOneSpectrum (𝓞 F)} (hvImpl : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v hvImpl
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' hgeImpl m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem subNeZeroDivNeZero_2 : RelativeInequalityAtCondition_9 := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have hValueNonneg : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have hValueNeZero_17 : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) hValueNonneg
  have hSubIdentity_43 : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one hValueNonneg, hδ]
    ring
  have hValueEqZero_25 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← hSubIdentity_43, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) hValueNonneg this
  have hXEqAdd : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ hValueNonneg]
    ring
  set T := S ∪ heightOneSpectrum δ with hT
  have hOneLeMul_7 : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v hvImpl
    simp only [hT, Finset.mem_union, not_or] at hvImpl
    by_contra h
    exact hvImpl.2 ((valuationIff_6 hValueNonneg).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v hvImpl hvSImpl => hvImpl (Finset.mem_union_left _ hvSImpl)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v hvImpl e heImpl
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v hvImpl)) (valuationLeOne_4 v heImpl))
  have hValuationIdentity_32 : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v hvImpl
    rw [hξ, map_div₀, hOneLeMul_7 v hvImpl, div_one]
  have hValuationIdentity_129 : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v hvImpl
    rw [hSubIdentity_43, map_div₀, hOneLeMul_7 v hvImpl, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have hLogarithmicRadicalEqBy := logarithmicRadicalLeLogIdeal_2 hValueNeZero_17 hValueEqZero_25 T m m r hm0 hm0 hr0
    (fun v hvImpl h => by
      rw [hValuationIdentity_32 v hvImpl] at h ⊢
      exact valuationLeWithZero_6 hp₁ (hST v hvImpl) h)
    (fun v hvImpl h => by
      rw [hValuationIdentity_32 v hvImpl] at h
      exact absurd (hsub v hvImpl e₁ he₁) (not_le.mpr h))
    (fun v hvImpl h => by
      rw [hValuationIdentity_129 v hvImpl] at h ⊢
      exact valuationLeWithZero_6 hp₂ (hST v hvImpl) h)
  have hValueNonnegIdentity_23 := valueNonneg_2 ξ
  have hValueNonnegIdentity_30 := valueNonneg_2 e₁
  have hValueNonnegIdentity_27 := valueNonneg_2 e₂
  have h0S := logIdealNonneg S
  have hAlgebraMapNeZero : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1Impl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hMBound : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have hDivLeDivOfNonnegLeftIdentity_5 : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left hValueNonnegIdentity_23 (by norm_num) hMBound
  have hLogEqBy_326 : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using subLeLog ξ 1
  have hLogEqBy_248 : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hMBound
  have hMinLeRightIdentity : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := subLeLog e₂ e₁
  have hTleImpl : logIdeal_2 T ≤ logIdeal_2 S + 2 * ht δ :=
    le_trans (logIdealBound _ _) (by linarith [logIdealLeMul δ])
  have habc := hA F hd ξ hValueNeZero_17 hValueEqZero_25
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [hXEqAdd]
    linarith [addLeLog_2 e₁ (ξ * δ), mulLeAdd_2 ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hLogIdentity_33 := abs_nonneg A
  nlinarith [mul_nonneg hLogIdentity_33 hValueNonnegIdentity_30, mul_nonneg hLogIdentity_33 hValueNonnegIdentity_27, mul_nonneg hLogIdentity_33 h0S,
    mul_nonneg hLogIdentity_33 hD]

end Corollaries
