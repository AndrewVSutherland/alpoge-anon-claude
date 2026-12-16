import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework

private theorem powIdentity_50 {J : ℝ} (hJImpl : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJImpl]
  congr 1
  ring

private theorem powLeExp_18 {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have hAlgebraMapNeZero : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle

private theorem binEntropyLePow_4 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (hNu : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (hq0Impl : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have ht0Impl : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have hq1Impl : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt hq0Impl
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq1Impl
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have subNeZero : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, subNeZero]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          add_le_add (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.binEntropyLeMul hq0Impl hq1Impl)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have hWithZeroIdentity_2 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

private theorem logLtCard {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (hJImpl : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have hPowEqBy_164 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have h6Impl := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at h6Impl
    linarith
  refine ⟨Arithmetic.E.primesInProof e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, hq1Impl, hq2Impl⟩ := Arithmetic.E.PairMemDomUpperData.powBoundInProof_135 he0 hq
    have hMulLeMulOfNonnegLeftIdentity_6 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (hMulLeMulOfNonnegLeftIdentity_6.trans hq1Impl), ?_⟩
    have hq0Impl : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp hq0Impl]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := hq2Impl
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [Arithmetic.E.PairMemDomUpperData.cardIdentity_44]
    have hc := Arithmetic.E.PairMemDomUpperData.filterInProof.leTransOneLePow e hPowEqBy_164
    have hE1Bound : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ hE1Bound (by norm_num)
      _ ≤ _ := hc

theorem hcardPar : CardConditionCondition_10 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨hlam, hLamEqFieldSimp, -, ⟨hLogNonneg_6, -, -⟩, -, hHcard, hByIdentity_2, htrImpl, hcard, hHcard_3, hHcard_6, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, hNLeQ, hParIdentity, hUt⟩, -, -, ⟨hcongInProof_3, hdegImpl⟩, ⟨-, -, -, heightLeFinrank⟩, -⟩ := hP.par
  have hLogIdentity_9 := hP.factorialBound.logBound_7
  obtain ⟨polynomialEqMvPolynomial, hAbove, filterGtElim, hAbove_3, hCardEquiv, -, hAbove_2, eη⟩ := hP.above.eq
  have hN := hP.num
  have hByIdentity_5 : (20 : ℝ) ≤ J := hP.factorialBound.powBoundInProof_9
  have hJ0Impl : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have hpowImpl := powIdentity_50 hJ0Impl
  have subNeZero_2 : w ^ 20 = J := by rw [hpowImpl]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [hpowImpl]; norm_num
  have e4 : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [hpowImpl]; norm_num
  have e5 : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [hpowImpl]; norm_num
  have hPowIdentity_90 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [hpowImpl]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans hLogNonneg_6
  have hSigma : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast hSigma
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have hvImpl : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hPowEqOneLePow_6 : (8 : ℝ) ≤ V := by exact_mod_cast hParIdentity
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hnuImpl : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNIdentity_2 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using hNIdentity_2 1 (by norm_num)
  have ht1Impl : 1 ≤ t := hu1.trans hut
  have ht0Impl : 0 ≤ t := by linarith
  have hl1Impl : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Impl).trans hlam
  rw [e2] at hLamEqFieldSimp
  rw [e4] at hHcard_3
  rw [e5] at hHcard_6
  have htwImpl : t ≤ w := by
    have hPowEqPowBound_2 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ ht1Impl (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := hLamEqFieldSimp
    nlinarith only [hPowEqPowBound_2, ht0Impl, hw1]
  have valuationInProof_86 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1Impl)).trans hLamEqFieldSimp
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (hNIdentity_2 k hk).trans htwImpl
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have hPowIdentity_315 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have hJV : J ≤ V * J := le_mul_of_one_le_left hJ0Impl (by linarith)
  have hMaxEqLeMaxRight_7 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [hNIdentity_2 2 (by norm_num)]
  have hWithZeroIdentity : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have hMulLeMulOfNonnegRightIdentity_35 := mul_le_mul_of_nonneg_right hnt ht0Impl
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := powLeExp_18 (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨hSigma, hn, hMulLeU_2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ht1Impl, ?_⟩, ⟨?_, hdegImpl, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (hNIdentity_2 30 (by norm_num)).trans ((le_self_pow₀ ht1Impl (by norm_num)).trans hlam)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [hCardEquiv, hAbove_3]
    linarith [hN.zilberPinkHeightsIdentity.1, hN.zilberPinkHeightsIdentity.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hCardEquiv, hAbove_3]
    exact hN.zilberPinkHeightsIdentity.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hl1Impl
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have zModCastHom_3 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := hNIdentity_2 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1Impl (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.ratFuncSubmodule := hHcard_3
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have depInProof_132 := hPowIdentity_315 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.algebraicIndependentEqZero ≤ 1
    exact htrImpl.trans ((div_le_one (by linarith)).2 ht1Impl)
  · change 2 * U ^ 13 < S.pmin
    rw [hAbove]
    have hp := hN.pmin
    rw [← subNeZero_2] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 3) ≤ V * J
    rw [polynomialEqMvPolynomial]
    have relIndexInProof_2 := hNIdentity_2 60 le_rfl
    refine le_trans ?_ hJV
    calc (U : ℝ) ^ 60 * (2000 * (S.ratFuncSubmodule : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.ratFuncSubmodule : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowIdentity_90]
    have hl' : S.lamBinEntropy_2 ≤ 24 * (w ^ 20) ^ 5 := by rw [subNeZero_2]; exact hByIdentity_2
    have zModCastHom_3 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, hPowIdentity_90, ← subNeZero_2]
    have hOrderBound := hPowIdentity_315 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.ratFuncSubmodule * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowIdentity_90, ← subNeZero_2]
    have depInProof_131 := hPowIdentity_315 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact hPowIdentity_315 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [hPowIdentity_90]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [subNeZero_2]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hWithZeroIdentity
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.memOfValuationLeOne - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [filterGtElim, hN.memOfValuationLeOne]
    have hInjectiveEqBy : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact hNIdentity_2 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.memOfValuationLeOne
    rw [filterGtElim, hN.memOfValuationLeOne]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.binEntropyBound q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q hq0Impl hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [hNIdentity_2 2 (by norm_num)]
    have hs := binEntropyLePow_4 hu hN1 hNe hn1 hnuImpl (hNIdentity_2 20 (by norm_num)) h2u hxt hq0Impl hq
    rw [← hN.memOfValuationLeOne, ← filterGtElim] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold SubReadSurjReadData.binEntropyBound
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.memOfValuationLeOne)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ hJV
    have pointsInProof_13 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ ht1Impl (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change logFinrank_2 A.F ≤ V * J
    refine le_trans ?_ hJV
    have hToBlocksEqSym : 0 ≤ indicatorIdentity_3 A.F n := by unfold indicatorIdentity_3; positivity
    have hdiff := hP.par.size.2.1
    have hQ1Impl : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (logFinrank_2 A.F) with h0 | h0
    · calc logFinrank_2 A.F ≤ (Q : ℝ) ^ 100 * logFinrank_2 A.F := le_mul_of_one_le_left h0 hQ1Impl
        _ ≤ (Q : ℝ) ^ 100 * (logInProof_4 A.F + logFinrank_2 A.F + indicatorIdentity_3 A.F n) := by
            gcongr
            linarith
        _ ≤ J := heightLeFinrank
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ ht1Impl (by norm_num))
  · change FinSupportMonomialMvPolynomialData A S.c₀
    rw [polynomialEqMvPolynomial]
    exact hP.elimInProof_3
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have hPowBound_96 := hPowIdentity_315 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have hMvPolynomialEqCoeff : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 hLogIdentity_9
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := hcongInProof_3
        unfold indicatorIdentity_2 at this
        omega
      unfold SubmoduleMaskElimMaskData.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have hUe : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := hNIdentity_2 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, offInProof, hOff_3⟩ := logLtCard hde (by linarith) hMvPolynomialEqCoeff hUe (by linarith)
    refine ⟨𝒬, offInProof, lt_of_le_of_lt ?_ hOff_3⟩
    have h0 : 0 ≤ A.dim := by linarith [A.one_le_dim]
    gcongr
    rw [hPowIdentity_90, ← subNeZero_2, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
