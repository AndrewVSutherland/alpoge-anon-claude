import P.NumberFieldHouses.SlopeTwoReduction.Rename
import P.NumberFieldHouses.SlopeTwoReduction.IsUnitWittVector
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos
import P.NumberFieldHouses.CandidateOrderBounds.MapPowCoeffIdentity

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem cardHlocNoeth : ArithmeticFlatCondition := by
  intro useInProof_2 sumElimInProof_5 inverseInProof_4 useInProof_3 E n a B hn ha placeCarrier_2
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak hM0Impl useInProof_6 hθ
  have hk3 : 3 ≤ k := ha.trans hak
  have hHouseIdentity_2 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := useInProof_2 F ι κ Φ Ψ n k c hn hHouseIdentity_2
  have hlocNoeth := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F
  obtain ⟨hValueNonneg_26, hU0Impl, hUse_10, hFrameIdentity_4⟩ := H.ne
  obtain ⟨-, hSizeIdentity_6, hLogIdentity_56, hLogIdentity_25, hSmall_10⟩ := H.small
  obtain ⟨-, hNormFinrankEqSmall⟩ := H.place
  have hValuePos_26 : 0 ≤ c.θ := by linarith
  have hk1Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkkImpl : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk2Impl : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowLeT_2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqLeSelfPow_74 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hPowEqPowLePowRight_182 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_122 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := arithmeticFlat_2 k with hk'
  have hHkIdentity : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', arithmeticFlat_2]
  have hLenIdentity : (81000 : ℝ) ≤ k' := by rw [hHkIdentity]; nlinarith
  have hValuePos_46 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with hJImpl
  have hIdealEqBy : 0 < J := mul_pos hValuePos_46 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ hIdealEqBy.ne'
  have ht' : t = 1 / k' := by rw [ht, hJImpl]; field_simp
  have ht0Impl : 0 ≤ t := by rw [ht']; positivity
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg hd1Impl])
  have evalAeval_8 : ((arithmeticFlat B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have castInProof_95 : B k' ≤ arithmeticFlat B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast hValuePos_46))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have hMulNeg : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast castInProof_95) evalAeval_8
  have hLogIdentity_237 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (arithmeticFlat B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast castInProof_95) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [hJImpl]; nlinarith
  have hMulLeJ : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have hcKImpl : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', arithmeticFlat_2]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have naturalInequalityAt_7 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', arithmeticFlat_2]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = subgroupInProof_7 at *
    generalize k ^ 4 = IntermediateFieldSubgroupEquiv at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have hfsImpl : logFinrank_4 n F ≤ c.θ := c.size.1
  have hLogFinrankIdentity_6 : 4 * logFinrank_4 n F ≤ J := by rw [hJImpl]; nlinarith
  have hq4 : logFinrank_4 n F ≤ 1 / 4 * J := by linarith
  have hMulEqHt : t * k' = 1 := by rw [ht']; field_simp
  have mulIdentity_19 : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx ht0Impl]
  have idealMembershipAddBound : t ≤ 1 / 4 := by simpa using mulIdentity_19 1 (by linarith)
  have hτ : ∀ l, logFinrank_4 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show logFinrank_4 n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, mulIdentity_19 _ (by rw [hHkIdentity]; nlinarith)⟩
    · show logFinrank_4 n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact hfsImpl, idealMembershipAddBound⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := naturalInequalityAt_7 f ψ
      show logFinrank_4 n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have h1Impl : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, mulIdentity_19 _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have hNormFinrankEqHlocNoeth_2 : normFinrank H.U ≤ varLocalHeight H.U := (hlocNoeth H.U H.U hU0Impl hU0Impl).2.1
  have hXMemBound : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ normFinrank H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (normFinrank H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast hValuePos_46), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [hJImpl, hHkIdentity]; nlinarith [mul_le_mul_of_nonneg_right hPowLeT_2 hValuePos_26]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ normFinrank H.U / J := by
        rw [le_div_iff₀ hIdealEqBy, mul_assoc, htJ]; exact hNormFinrankEqSmall
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have hValueNonneg_63 : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hM0Impl hUse_10) hFrameIdentity_4) hU0Impl
  have hNormFinrankEqBy_2 : normFinrank M' ≤ (k' : ℝ) * J := by
    rw [hM', (hlocNoeth _ _ (mul_ne_zero (mul_ne_zero hM0Impl hUse_10) hFrameIdentity_4) hU0Impl).2.2.1,
      (hlocNoeth _ _ (mul_ne_zero hM0Impl hUse_10) hFrameIdentity_4).2.2.1, (hlocNoeth _ _ hM0Impl hUse_10).2.2.1]
    have hMle := (hlocNoeth H.M H.M hUse_10 hUse_10).2.1
    rw [hJImpl, hHkIdentity]
    nlinarith [mul_le_mul_of_nonneg_right hPowLeT_2 hValuePos_26, mul_le_mul_of_nonneg_right hk2Impl hValuePos_26,
      mul_le_mul_of_nonneg_right hkkImpl hValuePos_26]
  have hcalc := placeCarrier_2 F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J hMulLeJ hcKImpl h1s h5 hLogIdentity_237
  obtain ⟨q, hq, realInProof_60, hq'⟩ := hcalc (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' hLogFinrankIdentity_6 hτ hXMemBound hValueNonneg_63 hNormFinrankEqBy_2
  have hlq := ArithmeticFlatCondition.logBound_222 k (B k') c.θ hk3 evalAeval_8 q hq.two_le realInProof_60
  have hLogEqLogPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hValuePos_26 hLogEqLogPos.le); rwa [le_div_iff₀ hLogEqLogPos] at this
  have hi2Impl : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ hLogEqLogPos] at this; exact this.le
  have hi0Impl : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ hLogEqLogPos, one_mul]; exact hlq.1)
  obtain ⟨Y, e, hUse_4, hPosIdentity_2, hYLeMax, hOneLeMul_6, hSubEqHydef, hSizeBoundIdentity, hcommInProof_2⟩ :=
    sumElimInProof_5 F ι κ Φ Ψ n k c H q i hk3 hHouseIdentity_2 hq.two_le hi1 hi2Impl hi0Impl
  have isCMCondition_4 : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [hJImpl, hHkIdentity]; nlinarith
  have hsize : ∀ l, RedBaseCondition n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (varLocalHeight (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, hUse_6, hErrBound⟩ := hSizeBoundIdentity l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left hErrBound (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(hUse_4 l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [hOneLeMul_6, htJ]; exact hi1
      · exact hUse_6.trans isCMCondition_4
    · exact hUse_6.trans isCMCondition_4
    · rw [(hSubEqHydef f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact hUse_6.trans isCMCondition_4
  have extInProof_5 : ∀ j, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (mvPolynomialExt c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    ArithmeticFlatCondition.useCard k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have lKCondition : ∀ j, (mvPolynomialExt c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    ArithmeticFlatCondition.useLeAdd k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have hAddEqHk : k + 3 ≤ k' := by simp only [hk', arithmeticFlat_2]; nlinarith
  have hMulIdentity_113 : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have toNatInProof_17 : ∀ j, CharZeroCondition k' (B k') J (mvPolynomialExt c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(lKCondition j).trans hAddEqHk, fun m => ?_⟩
    have hb : |(mvPolynomialExt c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (extInProof_5 j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have hlpImpl := (ArithmeticFlatCondition.logBound_84 (Nat.succ_le_of_lt (by positivity)) hb).trans
      (ArithmeticFlatCondition.logLeMul_14 k hk3)
    have hLogEqLogNonneg_18 : 0 ≤ Arithmetic.intLogHeight ((mvPolynomialExt c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold Arithmetic.intLogHeight; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * Arithmetic.intLogHeight ((mvPolynomialExt c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul hMulNeg hlpImpl hLogEqLogNonneg_18 hValuePos_26
      _ ≤ J := by rw [hJImpl, hHkIdentity]; nlinarith [mul_le_mul_of_nonneg_left hMulIdentity_113 hValuePos_26]
  obtain ⟨p, hp, σ, hpq, hCardIdentity_15, hkp, hkill⟩ := hq' Y e (mvPolynomialExt c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨toNatInProof_17 j, hcommInProof_2 j⟩) (fun _ _ => hPosIdentity_2)
  obtain ⟨submoduleMatrix_20, hDegreeOfNeZero⟩ := (ArithmeticFlatCondition.isUnitWittVector_6 (K := ResidueGeometry.PrimeFieldClosure p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → WittVectorSubfieldCarrier p := fun l => submoduleMatrix_20 ^ e l * σ (Y l)
  have hSubmoduleMatrixIdentity_3 : ∀ l, z' l = submoduleMatrix_20 ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [hSubmoduleMatrixIdentity_3, ← mul_assoc, ← mul_pow, hDegreeOfNeZero, one_pow, one_mul]
  have hK := hkill z' hz'
  have hIsUnitEqSubmoduleMatrix : IsUnit submoduleMatrix_20 := ⟨⟨submoduleMatrix_20, q, by rw [mul_comm]; exact hDegreeOfNeZero, hDegreeOfNeZero⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using hCardIdentity_15
  have hIsUnitIdentity_26 : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hIsUnitIdentity_28 : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hPowBound_104 : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', arithmeticFlat_2]; nlinarith
  have hNormLeMul : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have hSubmoduleEqBy_11 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [hNormLeMul f]))
  have inrInProof_39 : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ ht0Impl
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (hNormLeMul f), Nat.cast_add]
    linarith
  have inrInl_55 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, submoduleMatrix_20 ^ i, hIsUnitEqSubmoduleMatrix.pow i, hIsUnitIdentity_26, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, hLamUse, hRelativeLogHeightEqExp⟩ := inverseInProof_4 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    hAddEqHk ht0Impl (fun l => rfl) inrInl_55 inrInProof_39 hP.1 hP.2
  have h0 := hK _ hLamUse
  set zzImpl : ι → WittVectorSubfieldCarrier p := fun l => (submoduleMatrix_20 ^ i) ^ c.w l * σ (c.z l) with hzzImpl
  have hInlIdentity_49 : (fun l => z' (.inl l)) = zzImpl := funext fun l => by
    show submoduleMatrix_20 ^ e (.inl l) * σ (Y (.inl l)) = (submoduleMatrix_20 ^ i) ^ c.w l * σ (c.z l)
    rw [(hUse_4 l).1, (hUse_4 l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, coeffInProof_53, realInProof_35⟩ := useInProof_3 p n k ι κ c.ρ zzImpl hn
  obtain ⟨hB1, -, -, -⟩ := useInProof_3 p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have fIdentity : ∀ R' : ExpSymSubmoduleValuationSubringData p n ι, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ => n) z' (castSuccEqLast p n R') =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl R' := fun R' => by rw [realInProof_35, hInlIdentity_49]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval zzImpl f = (submoduleMatrix_20 ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [ArithmeticFlatCondition.mvPolynomialIdentity_7]
    exact ArithmeticFlatCondition.aevalIdentity_280 c.w (submoduleMatrix_20 ^ i) (fun l => σ (c.z l)) f D hf
  have kInProof : ∀ j, aeval zzImpl (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have hArithmeticFunctionBound : ∀ f, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (mvPolynomialSubfield p n (c.Λ f)) =
      ((submoduleMatrix_20 ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have hUseIdentity : ∀ f, ∀ ψ ∈ c.use f, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (mvPolynomialSubfield p n (c.μ f ψ)) =
      ((submoduleMatrix_20 ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (mvPolynomialSubfield p n (c.Λ f)) *
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl P = ∑ ψ ∈ c.use f,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (mvPolynomialSubfield p n (c.μ f ψ)) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (R f ψ) := fun f => by
    have := coeffInProof_53 kInProof _ (hRelativeLogHeightEqExp f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, fIdentity] at h0
  have hIsUnitEqIsUnitIffNeZero : IsUnit (z' (.inr (.inl 1))) := by rw [hSubmoduleMatrixIdentity_3, hYLeMax]; exact (hIsUnitEqSubmoduleMatrix.pow _).mul hIsUnitIdentity_28
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (Arithmetic.AllDegreesForm.BinaryForms.PrimeIsUnitCondition_2.coeffNeZero hIsUnitEqIsUnitIffNeZero))
    · exact h
  have htermImpl : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (R f ψ) = (submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) zzImpl (mvPolynomialSubfield p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [hUseIdentity f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, hSubmoduleMatrixIdentity_3, (hSubEqHydef f ψ).1, (hSubEqHydef f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) = submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (submoduleMatrix_20 ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, hSubmoduleEqBy_11 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, hArithmeticFunctionBound f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => htermImpl f, ← Finset.sum_mul] at hsum
  have isIntegralInProof_184 : ∑ f, (submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (submoduleMatrix_20 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) _ _]
    rw [sum_pow_char_pow]
  rw [isIntegralInProof_184] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (Arithmetic.AllDegreesForm.BinaryForms.PrimeIsUnitCondition_2.coeffNeZero ((hIsUnitEqSubmoduleMatrix.pow _).mul hPowBound_104)))
  · exact h

end Arithmetic.Flat
