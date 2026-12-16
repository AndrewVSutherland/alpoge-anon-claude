import P.NumberFieldHouses.SlopeTwoReduction.Omega
import P.NumberFieldHouses.SlopeTwoReduction.PowIdentity
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos3

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module

namespace ArithmeticFlatCondition_12

variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_153 : 0 ≤ cfInProof F := by
  unfold cfInProof
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem notIsUnit_4 : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem houseBound_39 (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end ArithmeticFlatCondition_12

open ArithmeticFlatCondition_12 ArithmeticFlatCondition_3 in
theorem hnormSize : ArithmeticFlatCondition_12 := by
  intro hFlatEqBy sumElimInProof_5 argumentInProof_2 isWeightedHomogeneous_33 F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, hfsImpl, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨hSupportedEqSubalgebra, hSizeIdentity_6, -, -, -⟩ := H.small
  obtain ⟨hahnSeriesSingle_10, -, -, hy'⟩ := H.flat
  have hValueNonneg_26 : H.Δ ≠ 0 := H.ne.1
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by linarith
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd1Impl
  have hRD : 0 ≤ cfInProof F := valueNonneg_153
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have hLogEqBy_345 : 40 * (1 + Real.log (finrank ℚ F)) ≤ logFinrank_4 n F := by
    unfold logFinrank_4
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have hValuePos_26 : 0 ≤ c.θ := by linarith
  have hLogIdentity_200 : 32 * (varLocalHeight H.Δ + Real.log (3 * finrankExp F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have extInProof_14 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have hPowEqPowLePowRight_111 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqMulLeMulOfNonnegRight_16 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right extInProof_14 hValuePos_26
  have hLogIdentity_3 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hLogIdentity_35 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hlam : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have hPowEqPowLePowRight_84 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_66 : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have hNormLeMul : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := hlam f; omega
  have hz : ∀ m : Fin 2, varLocalHeight (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, hM0Impl, hIdealIdentity_13, hM3, hOneBound_32, hst⟩ := isWeightedHomogeneous_33 F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ hValueNonneg_26 (hz 0) (hz 1)
    hLogIdentity_200 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at hOneBound_32 hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hOneBound_32 (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have hLogEqLogNatCastNonneg : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (hOneBound_32 v)
    rw [Real.log_exp, Real.log_mul hd0Impl.ne' hpos.ne'] at h1
    linarith
  have hLogBound_38 : c.θ - 9 - Real.log (finrank ℚ F) ≤ normFinrank a := by
    have hs := ArithmeticFlatCondition_4.finrankEqInfinitePlace a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hLogEqLogNatCastNonneg w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle hd0Impl
  have logMax_18 : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (houseBound_39 _ _ j).trans ?_
    have h0 := (houseLeExp (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (houseLeExp (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have hLogEqBy_76 : varLocalHeight a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hValuePos_26)
    refine (logBound_76 hB logMax_18).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) hd0Impl.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) hValueNonneg_26
  obtain ⟨m, hAddBound_15, hBBound_7⟩ := argumentInProof_2 F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at hAddBound_15 hBBound_7
  have filterInProof_54 : β ≠ 0 := by
    intro h0
    apply notIsUnit_4 (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have hLogEqLogBound_4 : varLocalHeight (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := logBound_76 (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have hbig : varLocalHeight (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * finrankExp F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have b1Impl := mulLeAdd_3 (((2 : ℤ) : 𝓞 F)) H.Δ
    have b2Impl : varLocalHeight H.Δ + Real.log (3 * finrankExp F) ≤ c.θ / 32 := by linarith
    have b3Impl : varLocalHeight (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + varLocalHeight H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add b3Impl hcard) le_rfl) ?_
    linarith
  have hLogIdentity_175 : varLocalHeight β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := hAddBound_15.trans hbig
  have hLogIdentity_325 : ∀ f, varLocalHeight (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (hBBound_7 f).trans hbig
  have hByIdentity_668 : RedBaseCondition n β := by
    have hF := hFlatEqBy (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (hahnSeriesSingle_10 _)).1
  have hByIdentity_861 : RedBaseCondition n a := by
    have hF := hFlatEqBy (𝓞 F) n
    have hz0Impl := (hwl (x 0)).2.2.1
    have hz1Impl := (hwl (x 1)).2.2.1
    have hj1 : RedBaseCondition n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ hz0Impl (hF.2.1 _ _ hj1 hz1Impl).2.2).1
  refine ⟨j, a, M, β, hj, ha0, hM0Impl, filterInProof_54, by linarith, by linarith, by linarith [modularFormCard.valueNonneg_7 M], by linarith, ?_⟩
  intro q i hq hi1 hi2Impl hi0Impl
  obtain ⟨Y', e', hMap_293, hU, hMLeY, hOneLeMul_6, matroidIsBaseIff, hYInProof_11, hEvalIdentity_2⟩ := sumElimInProof_5 F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 hi2Impl hi0Impl
  have hInlIdentity_74 : ∀ l, Y' (.inl l) = c.z l := fun l => (hMap_293 l).1
  have hInlEqMul_2 : ∀ l, e' (.inl l) = c.w l * i := fun l => (hMap_293 l).2
  set L : ℝ := Real.log q with hLdef
  have hq1Impl : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hq1Impl
  have hLogEqLogNonneg_9 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi0Impl
  have hiL : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have hIsIntegralIdentity_4 : c.θ ≤ i * L + L := by linarith
  have hPowEqMulLeMulOfNonnegRight_22 : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right extInProof_14 hL.le
  have hPowEqMulLeMulOfNonnegRight_24 : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_111 hL.le
  have hPowEqBy_354 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hIsIntegralIdentity_4 (by positivity)
  have hPowEqMulLeMulOfNonnegLeft_26 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have hPowEqBy_337 : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have hPowIdentity_857 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have hh1Impl : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have hh2Impl : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have hMulIdentity_332 : 2 * (h : ℝ) ≤ i := by exact_mod_cast hh1Impl
  have hAddIdentity_277 : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hh2Impl
  have hMulEqBy_191 : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hMulIdentity_332 hL.le; linarith
  have hAddEqBy_58 : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right hAddIdentity_277 hL.le; linarith
  have hMulIdentity_283 : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have hLogBound_38 : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have hNpos : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have hPowBound_4 : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [hLogBound_38]; linarith)).trans_eq (Real.exp_log hNpos)
  obtain ⟨s, t, hYInProof_9, hAevalNeDiscr, hNM, hls, hlt⟩ := hst _ hPowBound_4
  rw [hLogBound_38] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : ExtMvPolynomialCarrier ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ExtMvPolynomialCarrier ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have existsAnalyticAtMulPos : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have sumLeIsNonarchimedean : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have wittVector_6 : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have valuationInProof_88 : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have hMapNeZeroIdentity_2 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have valuationLePow_5 : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have zMod_11 : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have singleIdentity : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have mvPolynomialSubring : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have etaleLam : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have mulBoundInProof_3 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have eyImpl : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have hAlgOfSizeEqBy_2 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      varLocalHeight X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        varLocalHeight X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have prodEqMul := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← hLdef]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := hNormLeMul f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have hexpImpl : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := hNormLeMul f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [existsAnalyticAtMulPos]; exact hInlIdentity_74 l, by rw [zMod_11]; exact hInlEqMul_2 l⟩, by rw [existsAnalyticAtMulPos]; exact hU,
    ⟨by rw [existsAnalyticAtMulPos]; exact hMLeY, by rw [zMod_11]; exact hOneLeMul_6⟩, fun f ψ => by rw [zMod_11]; exact (matroidIsBaseIff f ψ).1, ⟨va, singleIdentity⟩,
    ⟨valuationInProof_88, by rw [mulBoundInProof_3, hh]⟩, fun f => ⟨valuationLePow_5 f, eyImpl f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [existsAnalyticAtMulPos, zMod_11]
      obtain ⟨h1, h2, h3⟩ := hYInProof_11 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, singleIdentity]
        refine ⟨hByIdentity_861, by linarith, by linarith⟩
      ·
        rw [sumLeIsNonarchimedean, mvPolynomialSubring]
        obtain ⟨s', hs'⟩ := hYInProof_9
        refine ⟨by rw [hs']; exact hahnSeriesSingle_10 s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [wittVector_6, etaleLam]
        obtain ⟨t', ht'⟩ := hAevalNeDiscr
        refine ⟨by rw [ht']; exact hahnSeriesSingle_10 t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [valuationInProof_88, mulBoundInProof_3]
        obtain ⟨M', hM'⟩ := hIdealIdentity_13
        refine ⟨by rw [hM']; exact hahnSeriesSingle_10 M', by linarith, by linarith⟩
      ·
        rw [hMapNeZeroIdentity_2, eβ]
        exact ⟨hByIdentity_668, hAlgOfSizeEqBy_2 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) hLogIdentity_175⟩
    ·
      rw [valuationLePow_5, eyImpl]
      obtain ⟨y'', hBaseChangeEqAdd⟩ := hy' f
      refine ⟨by rw [hBaseChangeEqAdd, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact hahnSeriesSingle_10 _,
        hAlgOfSizeEqBy_2 _ _ (hef f).1 (hef f).2 (hLogIdentity_325 f)⟩
  ·
    have hq0Impl : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have primrecGtEncode : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, existsAnalyticAtMulPos, zMod_11]
    have hInlIdentity_42 : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, existsAnalyticAtMulPos, zMod_11, hInlIdentity_74, hInlEqMul_2]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [mvPolynomialInProof_313]
      rw [aeval_rename, primrecGtEncode]
      exact hEvalIdentity_2 r
    ·
      simp only [mvPolynomialInProof_313, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, singleIdentity, existsAnalyticAtMulPos, zMod_11, hInlIdentity_74, hInlEqMul_2, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [mvPolynomialInProof_313, map_sub, map_mul, aeval_X]
      simp only [valuationInProof_88, mulBoundInProof_3, sumLeIsNonarchimedean, mvPolynomialSubring, va, singleIdentity, wittVector_6, etaleLam, existsAnalyticAtMulPos, zMod_11, hInlIdentity_74, hInlEqMul_2, hw 1, one_mul]
      rw [powIdentity_193 _ _ (show 6 * i + i = 7 * i by ring),
        powIdentity_193 _ _ (show 6 * i + i = 7 * i by ring)]
      have hpowImpl : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [hpowImpl]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ hq0Impl)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [mvPolynomialInProof_313]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have hmuImpl : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, hInlIdentity_42, aevalIdentity_85 c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [hMapNeZeroIdentity_2, eβ, existsAnalyticAtMulPos, zMod_11, (matroidIsBaseIff f ψ).2 hψ, (matroidIsBaseIff f ψ).1, valuationLePow_5, eyImpl, min_eq_left hmuImpl]
        rw [powIdentity_193 _ _ rfl, powIdentity_193 _ _ (hexpImpl f ψ)]
        push_cast
        ring
      · simp

end Arithmetic.Flat
