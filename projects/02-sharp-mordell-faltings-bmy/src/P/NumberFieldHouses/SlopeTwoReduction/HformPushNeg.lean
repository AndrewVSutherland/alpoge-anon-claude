import P.NumberFieldHouses.SlopeTwoReduction.Omega
import P.NumberFieldHouses.SlopeTwoReduction.Rename
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module

namespace ArithmeticFlatCondition_11

theorem numberFieldNonneg (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * arithmeticFlat_2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (realInProof_60 : (q : ℝ) ≤ 2 * ((arithmeticFlat_2 k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ arithmeticFlat_2 k * θ := by
  set K : ℝ := ((arithmeticFlat_2 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, arithmeticFlat_2]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hCoefficientNormEqMulPos : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hs2Impl : 0 ≤ s ^ 2 := sq_nonneg _
  have hIcoMembership : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right hs2Impl hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have hValuePos_26 : 0 ≤ θ := le_trans (sq_nonneg _) hIcoMembership
  have hr2Impl : r ^ 2 = θ := Real.sq_sqrt hValuePos_26
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le hIcoMembership
  have hr0 : 0 < r := by linarith
  have hIsIntegralEqTowerTop : K * θ ≤ r ^ 3 := by rw [← hr2Impl]; nlinarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have differentiableOnEqExp : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log hq0Impl realInProof_60
    have hMulEqLtOfLtOfLe_3 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left hIcoMembership (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log hMulEqLtOfLtOfLe_3 hIsIntegralEqTowerTop
    rw [Real.log_pow] at e2
    have e3Impl := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have negYInProof : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have hPowEqPowNonneg_22 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right hPowEqPowNonneg_22 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← hr2Impl]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem aevalIdentity_63 {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem mvPolynomialInProof_914 {σ' : Type} (j : ℕ) (s : σ') :
    ArithmeticFlatCondition.CoeffSubmoduleDepCondition ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem useCard_2 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (ρ i) (2 ^ k)) (hΛ : ∀ f, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    ArithmeticFlatCondition.CoeffSubmoduleDepCondition (mvPolynomialInProof_313 ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((ArithmeticFlatCondition.useCard k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((ArithmeticFlatCondition.mvPolynomialInProof_635 _).intermediateFieldGt (ArithmeticFlatCondition.mvPolynomialInProof_635 _)).intermediateFieldGt
        (mvPolynomialInProof_914 j _)).mono (by nlinarith)
    · exact (((ArithmeticFlatCondition.mvPolynomialInProof_635 _).intermediateFieldGt ((ArithmeticFlatCondition.mvPolynomialInProof_635 _).genMvPolynomial _)).intermediateFieldGt
        ((ArithmeticFlatCondition.mvPolynomialInProof_635 _).genMvPolynomial _)).mono (by nlinarith)
  · simp only [mvPolynomialInProof_313]
    split_ifs with hψ
    · exact (((ArithmeticFlatCondition.mvPolynomialInProof_635 _).genMvPolynomial _).intermediateFieldGt
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).genMvPolynomial _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem useLeAdd_2 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (mvPolynomialInProof_313 ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have ecInProof_2 : ∀ s t : ExtMvPolynomialCarrier ι Φ Ψ, (X s * X t : MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    ArithmeticFlatCondition.totalDegreeLeAdd_12 s (by rw [totalDegree_X])
  have hX : ∀ s : ExtMvPolynomialCarrier ι Φ Ψ, (X s : MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have hRatFuncEqHahnSeries : ∀ s : ExtMvPolynomialCarrier ι Φ Ψ, ((j : MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (ArithmeticFlatCondition.useLeAdd k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((hRatFuncEqHahnSeries _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((ecInProof_2 _ _).trans (by omega)))) ((ecInProof_2 _ _).trans (by omega)))
  · simp only [mvPolynomialInProof_313]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((ecInProof_2 _ _).trans (by omega))
        ((ArithmeticFlatCondition.totalDegreeLeAdd_12 _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem mulBoundInProof_320 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * arithmeticFlat_2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ arithmeticFlat_2 k * θ := by
  have hSMemQ : Q * (4 * k + 3) ≤ 100 * arithmeticFlat_2 k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * arithmeticFlat_2 k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < arithmeticFlat_2 k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * arithmeticFlat_2 k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hSMemQ.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hValuePos_26 : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ arithmeticFlat_2 k := by exact_mod_cast (show 1 ≤ arithmeticFlat_2 k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ arithmeticFlat_2 k * θ := le_mul_of_one_le_left hValuePos_26 hK

end ArithmeticFlatCondition_11

set_option maxHeartbeats 1000000 in
theorem hformPushNeg : ArithmeticFlatCondition_11 := by
  intro useInProof_2 useInProof_3 midInProof_2 mulPos_22 useInProof_4 E n a B hE hn ha placeCarrier_2
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ hMatrixIdentity_33 hak hx hform
  by_contra hlt
  push_neg at hlt
  have hk3 : 3 ≤ k := ha.trans hak
  have hHouseIdentity_2 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := useInProof_2 F ι κ Φ Ψ n k c hn hHouseIdentity_2
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, hAddMembershipDisjSum, hUse_7, hUse_5, hMulEqBy_50, hvalImpl⟩ := midInProof_2 F ι κ Φ Ψ n k c H x hn hk3 hHouseIdentity_2 hx
  set k' : ℕ := arithmeticFlat_2 k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with hJImpl
  set t : ℝ := c.θ / J with ht
  have hd1Impl : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ hd1Impl
  have overInProof_24 : ((arithmeticFlat B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hd1Impl (by omega)) (by positivity)) hlt
  have hPowIdentity_718 : (((100 * arithmeticFlat_2 k * (B (arithmeticFlat_2 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have hPowBound_102 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have hOneLeExp : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * arithmeticFlat_2 k * (B (arithmeticFlat_2 k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) hPowIdentity_718
  have hValuePos_26 : 0 < c.θ := by linarith
  have hJ0Impl : 0 < J := by positivity
  have ht1Impl : t = 1 / k' := by rw [ht, hJImpl]; field_simp
  have ht0Impl : 0 ≤ t := by rw [ht1Impl]; positivity
  let τ : ExtMvPolynomialCarrier ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → ExtMvPolynomialCarrier ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let sigmaInProof : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set ArithmeticActionDenCondition : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have hlocNoeth := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F
  have hNormLeMul : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hPowLeT_2 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have hPowIdentity_89 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hPowEqPowLePowRight_84 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_185 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hUse : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hAddEqHk_2 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [hPowIdentity_89]; push_cast; ring
  have hPowEqPowLePowRight_207 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have hLeMulOfOneLeLeftIdentity : c.θ ≤ J := by rw [hJImpl]; exact le_mul_of_one_le_left hValuePos_26.le hPowBound_102
  have hPowEqOneLePow_97 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hpowImpl : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ hValuePos_26.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left hUse (by positivity)
  have hp0 := hpowImpl 0
  have hp1 := hpowImpl 1
  have hp2 := hpowImpl 2
  have hp3 := hpowImpl 3
  norm_num at hp0 hp1 hp2 hp3
  have hfsImpl : logFinrank_4 n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have hcard1 : Fintype.card (ExtMvPolynomialCarrier ι Φ Ψ) ≤ 7 * a := by
    simp only [ExtMvPolynomialCarrier, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [hMatrixIdentity_33]
  have hcard2 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [hMatrixIdentity_33]
  have topInProof_63 : B k' ≤ arithmeticFlat B k := by
    unfold arithmeticFlat
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have hBLeSubmoduleSystem : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 topInProof_63
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (arithmeticFlat B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := hLeMulOfOneLeLeftIdentity
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → logFinrank_4 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 hValuePos_26.le; linarith
    · rw [ht1Impl, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hLogFinrankEqBy_4 : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → logFinrank_4 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [hAddEqHk_2]; linarith
  have hMulEqFieldSimp_7 : (k' : ℝ) / 4 * t = 1 / 4 := by rw [ht1Impl]; field_simp
  have hτ : ∀ l, logFinrank_4 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have depCondition_6 : logFinrank_4 n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [hAddEqHk_2]; linarith) le_rfl
      rwa [hMulEqFieldSimp_7] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact hLogFinrankEqBy_4 (c.w l) h1 (by omega)
    · show logFinrank_4 n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using hLogFinrankEqBy_4 1 le_rfl (by omega)
      · exact depCondition_6
    · exact depCondition_6
    · cases b
      · have algebraMapInProof_166 := hNormLeMul f
        exact hLogFinrankEqBy_4 (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact depCondition_6
    · show logFinrank_4 n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using hLogFinrankEqBy_4 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [hAddEqHk_2]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact depCondition_6
    · have algebraMapInProof_166 := hNormLeMul f
      exact hLogFinrankEqBy_4 (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have hNeInProof := H.ne
  have hUse_2 : ArithmeticActionDenCondition ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hNeInProof.2.2.1 hNeInProof.2.2.2) hNeInProof.2.1) ha₁) hM₁) hβ
  have hNormFinrankEqHlocNoeth : ∀ y : 𝓞 F, y ≠ 0 → normFinrank y ≤ varLocalHeight y := fun y hy => (hlocNoeth y y hy hy).2.1
  have hNormFinrankEqSmall : normFinrank H.U ≤ 14 * k ^ 3 * c.θ := (hNormFinrankEqHlocNoeth _ hNeInProof.2.1).trans H.small.2.2.2.1
  have hNormFinrankIdentity_6 : normFinrank a₁ ≤ 2 * c.θ := (hNormFinrankEqHlocNoeth _ ha₁).trans hUse_7
  have hXMemBound : ∀ jjImpl < 2, g jjImpl ≤ k' ∧ sigmaInProof jjImpl ∣ ArithmeticActionDenCondition ∧ normFinrank (sigmaInProof jjImpl) ≤ J / 4 ∧ 0 ≤ γ jjImpl ∧
      γ jjImpl + 1 / k' ≤ g jjImpl * (normFinrank (sigmaInProof jjImpl) / J) := by
    intro jjImpl hjj
    have hJLeLog : J = k' * c.θ := hJImpl
    have hPowEqOneLePow_4 : (1 : ℝ) / k' = c.θ / J := by rw [hJLeLog]; field_simp
    interval_cases jjImpl
    · simp only [g, sigmaInProof, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [hJLeLog, hAddEqHk_2]; linarith
      · have hp := H.place.2
        rw [← ht1Impl, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ hJ0Impl.le
        push_cast at hp ⊢; linarith
    · simp only [g, sigmaInProof, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [hJLeLog, hAddEqHk_2]; linarith
      · rw [hPowEqOneLePow_4, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (normFinrank a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * normFinrank a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ hJ0Impl.le
        push_cast
        have := mul_le_mul_of_nonneg_left hAddMembershipDisjSum (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have hNormFinrankEqBy_3 : normFinrank ArithmeticActionDenCondition ≤ k' * J := by
    have e1 := (hlocNoeth _ _ hNeInProof.2.2.1 hNeInProof.2.2.2).2.2.1
    have n1 := mul_ne_zero hNeInProof.2.2.1 hNeInProof.2.2.2
    have e2 := (hlocNoeth _ _ n1 hNeInProof.2.1).2.2.1
    have n2Impl := mul_ne_zero n1 hNeInProof.2.1
    have e3Impl := (hlocNoeth _ _ n2Impl ha₁).2.2.1
    have toNNRealSubmodule := mul_ne_zero n2Impl ha₁
    have e4 := (hlocNoeth _ _ toNNRealSubmodule hM₁).2.2.1
    have powBoundInProof_3 := mul_ne_zero toNNRealSubmodule hM₁
    have e5 := (hlocNoeth _ _ powBoundInProof_3 hβ).2.2.1
    have b1Impl := (hNormFinrankEqHlocNoeth _ hNeInProof.2.2.1).trans H.small.2.2.1
    have b2Impl := H.small.2.2.2.2
    have b4Impl := (hNormFinrankEqHlocNoeth _ hM₁).trans hUse_5
    have pointSubmoduleLePow := (hNormFinrankEqHlocNoeth _ hβ).trans hMulEqBy_50
    rw [hMb, e5, e4, e3Impl, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [hJImpl, hAddEqHk_2]
    rw [this]
    have hsum : normFinrank H.M + normFinrank Θ + normFinrank H.U + normFinrank a₁ + normFinrank M₁ + normFinrank β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have h0Impl : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left h0Impl (by linarith)
  have hcalc := placeCarrier_2 F (ExtMvPolynomialCarrier ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J hcard1 hcard2 (by omega)
    (by omega) hBLeSubmoduleSystem
  obtain ⟨q, hq, realInProof_60, hq'⟩ := hcalc pl sigmaInProof g τ γ ArithmeticActionDenCondition (by linarith) hτ hXMemBound hUse_2 hNormFinrankEqBy_3
  obtain ⟨hlq, hLogBoundArithmeticFlat⟩ := ArithmeticFlatCondition.logBound_222 k (B (arithmeticFlat_2 k)) c.θ hk3 hPowIdentity_718 q hq.two_le realInProof_60
  have hLqNonneg : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hPowEqLeMulOfPosRight : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hValuePos_26.le hLqNonneg.le)
    rw [← hi] at this
    exact (le_div_iff₀ hLqNonneg).1 this
  have hLogEqBy_252 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ hLqNonneg).1 this.le)
  have hi0Impl : 0 < i := Nat.floor_pos.2 ((one_le_div hLqNonneg).2 hlq)
  obtain ⟨Y, e, hUse_4, hPosIdentity_2, ⟨hYLeMax, hOneLeMul_6⟩, ecInProof_3, ⟨hLamIdentity, hSingleIdentityDivisibility⟩, ⟨hUse_12, hUse_9⟩, hLamIdentity_24, hSizeBoundIdentity, hcommInProof_2⟩ :=
    hvalImpl q i hq.two_le hPowEqLeMulOfPosRight hLogEqBy_252 hi0Impl
  have hptImpl : ∀ l, RedBaseCondition n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (varLocalHeight (Y l) - e l * Real.log q) ≤ J := by
    have hErrBound := ArithmeticFlatCondition_11.numberFieldNonneg k (B k') c.θ (1 + Real.log (finrank ℚ F)) hk3 hd1Impl overInProof_24 q hq.two_le realInProof_60
    have eqnCondition_7 : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (hSizeBoundIdentity l).2.1
      have hPowIdentity_845 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [hJImpl, hAddEqHk_2]; linarith
    have hTendstoGtLog : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPowEqLeMulOfPosRight (by positivity)
    intro l
    obtain ⟨hf, hOneIdentity_13, hlh⟩ := hSizeBoundIdentity l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact hTendstoGtLog (c.w l) _ (hUse_4 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using hTendstoGtLog 1 _ (by rw [hOneLeMul_6, one_mul])
        · exact eqnCondition_7 _
      · exact eqnCondition_7 _
      · cases b
        · exact hTendstoGtLog _ _ (ecInProof_3 f ψ)
        · exact eqnCondition_7 _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using hTendstoGtLog 1 _ (by rw [hSingleIdentityDivisibility, one_mul])
        · subst h3
          rw [hUse_9]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact eqnCondition_7 _
      · exact hTendstoGtLog _ _ (hLamIdentity_24 f).2
    · calc ((B k' : ℕ) : ℝ) * (varLocalHeight (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := hErrBound
  have toNatInProof_17 : ∀ r, CharZeroCondition k' (B k') J (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have continuousInProof_99 : ∀ i, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have hCardLePow_2 : ∀ f, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have hNormBound_3 : ∀ f, ∀ ψ ∈ c.use f, ArithmeticFlatCondition.CoeffSubmoduleDepCondition (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(ArithmeticFlatCondition_11.useLeAdd_2 k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := ArithmeticFlatCondition_11.useCard_2 k j _ _ _ _ x continuousInProof_99 hCardLePow_2 hNormBound_3 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hlpImpl := ArithmeticFlatCondition.logBound_84 (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left hlpImpl (Nat.cast_nonneg _)) ?_
    apply ArithmeticFlatCondition_11.mulBoundInProof_320 k (B k') c.θ (1 + Real.log (finrank ℚ F)) hk3 hd1Impl overInProof_24
    have hd0Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (ArithmeticFlatCondition.logLeMul_14 k hk3)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hHouseIdentity_2
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have h8Impl : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h8Impl
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have hAlgebraMapNeZero := Real.log_nonneg hd0Impl
      push_cast at h8Impl
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, hCardIdentity_15, hkp, hkill⟩ := hq' Y e (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j) hptImpl
    (fun r => ⟨toNatInProof_17 r, hcommInProof_2 r⟩) (fun jjImpl hjj => by interval_cases jjImpl <;> simp [pl, sigmaInProof, hPosIdentity_2, hLamIdentity])
  obtain ⟨submoduleMatrix_20, hDegreeOfNeZero⟩ : ∃ submoduleMatrix_20 : WittVectorSubfieldCarrier p, (q : WittVectorSubfieldCarrier p) * submoduleMatrix_20 = 1 := by
    have hNeInProof : ((q : ℕ) : ResidueGeometry.PrimeFieldClosure p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : WittVectorSubfieldCarrier p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) q
      rw [show (q : WittVectorSubfieldCarrier p).coeff 0 = WittVector.constantCoeff (q : WittVectorSubfieldCarrier p) from rfl, this]
      exact hNeInProof)
    exact hu.exists_right_inv
  let z' : ExtMvPolynomialCarrier ι Φ Ψ → WittVectorSubfieldCarrier p := fun l => submoduleMatrix_20 ^ e l * σ (Y l)
  have hz' : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, hDegreeOfNeZero, one_pow, one_mul]
  have hK := hkill z' hz'
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := hform p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨hOneBound_33, hHkk_2⟩ := mulPos_22 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' ht0Impl
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := hNormLeMul f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) ht0Impl)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := hNormLeMul f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) ht0Impl)
    hmem
  let powBoundAddBoundLe : Fin 6 → ExtMvPolynomialCarrier ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := useInProof_4 p n k (2 * k + 2) k' (60 * k ^ 4) j δ (ExtMvPolynomialCarrier ι Φ Ψ) _ powBoundAddBoundLe (.inr (.inl false)) (.inr (.inl true))
    (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn listHeightLog hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, powBoundAddBoundLe]) (by simp [g]) hOneBound_33 (by
      apply le_of_eq
      simp [τ, γ, powBoundAddBoundLe]
      ring) hHkk_2
  have h0 := hK _ h2
  rw [(useInProof_3 p n k' (ExtMvPolynomialCarrier ι Φ Ψ) _ (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (powBoundAddBoundLe 2) ^ k * X (powBoundAddBoundLe 5) ^ (60 * k ^ 4 + k))) := by
    have hIsUnitEqSubmoduleMatrix : IsUnit submoduleMatrix_20 := ⟨⟨submoduleMatrix_20, q, by rw [mul_comm]; exact hDegreeOfNeZero, hDegreeOfNeZero⟩, rfl⟩
    have hUse_3 := hCardIdentity_15
    simp only [hMb, map_mul] at hUse_3
    have uβ := isUnit_of_mul_isUnit_right hUse_3
    have r1 := isUnit_of_mul_isUnit_left hUse_3
    have hIsUnitOfMulIsUnitRightIdentity := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have arithmeticActionDistBound := isUnit_of_mul_isUnit_right r2
    have addBound := isUnit_of_mul_isUnit_left r2
    have zMod_4 := isUnit_of_mul_isUnit_left addBound
    have matrixInProof_133 := isUnit_of_mul_isUnit_left zMod_4
    have hIsUnitOfMulIsUnitRightIdentity_2 := isUnit_of_mul_isUnit_right zMod_4
    have htermImpl : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        submoduleMatrix_20 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (submoduleMatrix_20 ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (hUse_4 l).1, (hUse_4 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, ArithmeticFlatCondition_11.aevalIdentity_63 σ (c.lead f).1.2.2.1]
      simp only [z', (hLamIdentity_24 f).1, (hLamIdentity_24 f).2, map_mul]
      have algebraMapInProof_166 := hNormLeMul f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul submoduleMatrix_20 i]
      ring
    have mvPowerSeriesPderiv : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (submoduleMatrix_20 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, htermImpl]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, mvPowerSeriesPderiv]
    refine ((IsUnit.mul ?_ (hIsUnitEqSubmoduleMatrix.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (hIsUnitEqSubmoduleMatrix.pow _).mul (by rw [hYLeMax]; exact matrixInProof_133)
    · rw [map_mul]; exact uβ.mul hIsUnitOfMulIsUnitRightIdentity_2
    · exact ((hIsUnitEqSubmoduleMatrix.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [hLamIdentity]; exact arithmeticActionDistBound)).pow _
    · exact ((hIsUnitEqSubmoduleMatrix.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [hUse_12]; exact hIsUnitOfMulIsUnitRightIdentity)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p))).ne_zero
  exact pow_ne_zero _ hc h0

end Arithmetic.Flat
