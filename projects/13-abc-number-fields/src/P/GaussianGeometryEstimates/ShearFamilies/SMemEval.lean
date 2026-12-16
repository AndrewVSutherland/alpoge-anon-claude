import P.RationalPointApproximation.Ultralimits.SupportLeUniv
import P.ResidueGeometry.PrimeErrorTerms.PowBoundAddBoundLamSqLeData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.HtsPminTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem powIdentity_259 {J : ℝ} (hJImpl : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJImpl]; congr 1; ring

theorem unfoldMulLeMulOfNonnegRight {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : PrimesPminLogPminData d n)
    {Z : σ → submoduleInProof_16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : SubmoduleFinrankBoundCondition S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : SubmoduleFinrankBoundCondition S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHeightInProof_8 E hE => (hq P hP logHeightInProof_8 E hE).trans he⟩

theorem sMemEval {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : PowBoundAddBoundLamSqLeData S b J t) (hB : ContainsSpecialLinearImpl n b C S.c₀ J t) (hClosedBallMembership : 0 ≤ X) (algebraicClosureInProof_18 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0Impl : 0 < k) (realInProof_48 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htsImpl : ht s ≤ J ^ (3 / 2 : ℝ))
    (hENNRealGt : eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.ringHomBound s) ≤ F.supportLeUniv S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      SubmoduleFinrankBoundCondition S (submoduleInProof_42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.ringHomBound s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.hLamNonneg k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.supportLeUniv S / S.η + 2 * (k + 1) * T)) :
    F.supportLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.ringHomBound s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SubmoduleFinrankBoundCondition S (submoduleInProof_42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.ringHomBound s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have hByIdentity_5 : (20 : ℝ) ≤ J := hB.powBoundInProof_9
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have hLogIdentity_12 : (20 : ℝ) ≤ t := by
    have h1 := hB.hLe_6.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have ht0Impl : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with starProjectionInProof
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0Impl _
  have hpowImpl : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => powIdentity_259 hJ0Impl j
  have formallyUnramifiedInProof_5 : J = u ^ 20 := by rw [← hpowImpl 20]; norm_num
  have hLogEqLogLeSubOneOfPos : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpowImpl 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpowImpl 30]; norm_num
  have hPowIdentity_382 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpowImpl 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [formallyUnramifiedInProof_5]; ring
  have isCMCondition_4 : J ^ 5 = u ^ 100 := by rw [formallyUnramifiedInProof_5]; ring
  have hValueNeZero_34 : J ^ 10 = u ^ 200 := by rw [formallyUnramifiedInProof_5]; ring
  have hbig : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← formallyUnramifiedInProof_5]; exact hB.hPowLeJ
  have htbImpl : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hbig
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hBBound
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Impl (by omega)
        _ ≤ u ^ 20 := hbig
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have httImpl : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1Impl hj).trans htu
  have hLeAddSelfIdentity : (20 : ℝ) ≤ u := by
    have := httImpl 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hIdealGtElim : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hUnderIdentity : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hClosedBallMembership algebraicClosureInProof_18 j
  have hMatrixIdentity_3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have kInProof : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := realInProof_48.trans ((hUnderIdentity 9).trans (httImpl 9 (by norm_num)))
  have valuationAeval : (H : ℝ) ≤ u := hH.trans ((hUnderIdentity 10).trans (httImpl 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hUnderIdentity 3).trans (httImpl 3 (by norm_num)))
  have sqrtInProof_22 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (realInProof_48.trans (hUnderIdentity 9)) (hρ.trans (hUnderIdentity (b + 16))) kInProof (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Impl (by omega)
      _ ≤ u ^ 2 := htbImpl
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hValueNonneg_53 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hValueNonneg_53)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact httImpl 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hAddBound_22 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hLogEqLogLeSubOneOfPos.le) hMatrixIdentity_3
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hCardIdentity_17 : F.supportLeUniv S ≤ u ^ 30 := by
    unfold BaseRedAlgebraMapOnFunData.supportLeUniv
    have a1 := hIdealGtElim 26 29 (by norm_num)
    have a2 := hIdealGtElim 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have coeffInProof_52 : F.supportLeUniv S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hCardIdentity_17
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htsImpl
  have hSLeUniv : d.D (F.ringHomBound s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hIdealGtElim 30 39 (by norm_num)
    have a2 := hIdealGtElim 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMulIdentity_55 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hPowIdentity_382]; push_cast; exact sqrtInProof_22
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hLeAddSelfIdentity hu0
    have h2 := hIdealGtElim 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpmImpl : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hValueNeZero_34]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨coeffInProof_52, hSLeUniv, hMulIdentity_55, unfoldMulLeMulOfNonnegRight S hR ?_ ?_⟩
  ·
    have hkInProof : (0 : ℝ) < k := Nat.cast_pos.mpr hk0Impl
    have hk1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0Impl
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedInProof_5, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hIdealGtElim 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkInProof]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1Impl]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.zilberPinkHeightsIdentity
    obtain ⟨-, hcb⟩ := hN.hLamNonneg k (∑ x, (a x : ℝ))
        (hku.trans (by rw [formallyUnramifiedInProof_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [formallyUnramifiedInProof_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
    have hltImpl : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0Impl hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hLogIdentity_12]
    have hc2Impl : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0Impl
    have hμ : 2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hENNRealGt, hcb, hc1, hc2Impl, hltImpl]
    have hsq : √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.hLamNonneg k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [isCMCondition_4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedInProof_5, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.supportLeUniv S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.supportLeUniv S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have differentiableOnEqExp : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hIdealGtElim 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', differentiableOnEqExp, valuationAeval]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hIdealGtElim 72 99 (by norm_num)
    have a2 := hIdealGtElim 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hLeAddSelfIdentity]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.HtsPminTheory
