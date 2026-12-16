module
public import P.GaloisReductionEstimates.EquivariantFamilies.FamZMod
public import P.EntropyEstimates.ScaleWindowEstimates.BinEntropyLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SubmoduleCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {κ m N : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}

theorem submoduleExtLePow {c : ℕ} (hc : 10 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hE : padicAlgCl c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (realInProof_62 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * binEntropyBound (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  set T := sc.T with hTdef
  have hTBound_2 : (100 : ℝ) ≤ T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, hPowBound_72, -⟩ := hE.logBound
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ coefficientNormInProof
  have hAddBound_15 : (1 : ℝ) ≤ g.β := isPreconnectedInProof_12.trans hPowBound_72
  have logInProof_149 : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with hMaxSqrtEqMax
  have hExpBound_10 : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
      _ ≤ ρ := pow_le_pow_left₀ hT0Impl.le logInProof_149 c
  have algebraMapInProof_148 : 1 ≤ ρ := le_trans (one_le_pow₀ coefficientNormInProof) hExpBound_10
  have kInProof : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have hMulLeT : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hPowLeT_3 : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ kInProof]
    calc (m : ℝ) ≤ T := hMulLeT
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 hT0Impl.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have hPowEqBy_542 : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
    simpa using this
  refine ⟨hPowLeT_3.trans hPowEqBy_542, algebraMapInProof_148, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with htdef
  have inlInProof_57 : 0 < sc.τ := sc.valuePos_2
  have he0 : 0 < sc.e := sc.valuePos
  have hEBound : sc.e ≤ 1 / T := sc.addLeLog
  have hPowEqBy_26 : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.hPowBound_2
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ hT0Impl]
      calc sc.e ≤ 1 / T := hEBound
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hPowEqBy_571 : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have ht0Impl : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := hPowLeT_3.trans hPowEqBy_571
    linarith
  have hPowEqBy_413 : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
    have h8Impl : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have submoduleDep_17 : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := binEntropyLeMul_2 ht0Impl (ht.trans hPowEqBy_413)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have hCardEqBy : binEntropyBound t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold binEntropyBound
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg hT0Impl.le 4)
        norm_num
        linarith
  have hMulLeMulOfNonnegLeftIdentity_6 : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have htermImpl : 50 * sc.e + (20 * sc.e + 20 * binEntropyBound t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have hcountImpl : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    rw [h2]
    have hmle : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul hmle realInProof_62 (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← hTdef]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hExpBound_9 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg hT0Impl.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos hT0Impl _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos hT0Impl _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos hT0Impl 2)))
    have hPowIdentity_222 : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.subfieldIdentity_2.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [hExpBound_9]; field_simp
      _ ≤ 1 := by rw [div_le_one hT0Impl]; exact hPowIdentity_222
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * binEntropyBound t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * binEntropyBound t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have rEqZero : 0 ≤ binEntropyBound t T := Real.sqrt_nonneg _
      apply mul_le_mul hcountImpl htermImpl (by linarith) (Real.rpow_nonneg hT0Impl.le _)
    _ ≤ ResidueFamilyEstimates.oneInProof sc 5 := hfin

section TruncCarrier

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem aevalIdentityLePow_2 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (hZImpl : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |aevalIdentity_6 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have hR0Impl : 0 ≤ R := (abs_nonneg _).trans (hZImpl 0)
  have htermImpl : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (hZImpl j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : aevalIdentity_6 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => htermImpl j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem univLeExp {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) {qInProof : ℝ}
    (hR1 : 1 ≤ qInProof) (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof)
    (realInProof_62 : (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : SpecAlgebraicClosureCarrier) (hvImpl : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈qInProof⌉₊ with hSubmoduleConditionEqMaxSubmodule
  set B : ℕ := (m + 1) * 4 ^ m * R with hBdefImpl
  have hZImpl : ∀ x α, |matrixInProof_47 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := matrixInProof_955 x α
    have h2 : qInProof ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|matrixInProof_47 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hNormLeX : ∀ x p, |artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have hR0Impl : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [hBdefImpl]
      nlinarith
    rcases hvImpl with rfl | rfl | rfl
    · simp only [artinLSeriesFilter_3, revAevalIdentity]
      have := aevalIdentityLePow_2 (m := m) (-1) (by norm_num) (fun l => matrixInProof_47 𝓔 N x (p.1, l)) R
        (fun j => hZImpl x _) p.2
      push_cast [hBdefImpl]; exact this
    · simp only [artinLSeriesFilter_3, revAevalIdentity]
      have := aevalIdentityLePow_2 (m := m) (-2) (by norm_num) (fun l => matrixInProof_47 𝓔 N x (p.1, l)) R
        (fun j => hZImpl x _) p.2
      push_cast [hBdefImpl]; exact this
    · simp only [artinLSeriesFilter_3, revAevalIdentity, Function.comp]
      exact (hZImpl x _).trans hB1
  set TrdegOverCondition := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : TrdegOverCondition => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (hNormLeX x p))
  have hCardEqBy_18 : Fintype.card TrdegOverCondition ≤ κ * (m + 1) := by
    simp only [TrdegOverCondition, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card TrdegOverCondition := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with hTdef
  have hTBound_2 : (100 : ℝ) ≤ T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hLogNonneg : 0 ≤ Real.log qInProof := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have factorialInProof_189 : (R : ℝ) ≤ 2 * qInProof := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ qInProof)
    linarith
  have hToNNRealEqBy_2 : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil qInProof; rw [← hSubmoduleConditionEqMaxSubmodule, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have hLogEqBy_9 : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log qInProof) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * qInProof)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [hBdefImpl]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have hprodImpl : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * qInProof) := by positivity
    have h6Impl : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * qInProof))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log qInProof)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log qInProof)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log qInProof) := by nlinarith
  have hn : (Fintype.card TrdegOverCondition : ℝ) ≤ κ * (m + 1) := by exact_mod_cast hCardEqBy_18
  have hexpImpl : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card TrdegOverCondition = Real.exp (Fintype.card TrdegOverCondition * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : CoeffEvalCondition 𝓔 N => artinLSeriesFilter_3 v i' (matrixInProof_47 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card TrdegOverCondition := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card TrdegOverCondition * Real.log (2 * B + 1)) := hexpImpl
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have hLogEqLogNonneg_88 : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with hValueNonneg_22 | hValueNonneg_22
      · have : Fintype.card TrdegOverCondition = 0 := Nat.eq_zero_of_le_zero (by simpa [hValueNonneg_22] using hCardEqBy_18)
        rw [this]; simp; linarith
      · have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast hValueNonneg_22
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hClosedBallMembership : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log qInProof) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log qInProof) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log qInProof) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have hExpBound_9 : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add hT0Impl]; norm_num
        have hMulEqFieldSimp_7 : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hT0Impl]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hT0Impl.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg hT0Impl.le _
        have hq0Impl : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0Impl.le _
        have listHeightLog : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0Impl.le _
        have hprodImpl : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log qInProof)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 realInProof_62 hClosedBallMembership hp0
        have hAddEqMulLeMulOfNonnegLeft : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 hq0Impl
        calc (Fintype.card TrdegOverCondition : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log qInProof)) :=
              mul_le_mul hn hLogEqBy_9 hLogEqLogNonneg_88 (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log qInProof))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← hMulEqFieldSimp_7]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 listHeightLog
          _ = T := hExpBound_9

end TruncCarrier

end ArtinLSeries.SubmoduleCondition_2
