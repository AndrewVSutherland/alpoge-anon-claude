import P.AbcPolynomialMethod.AllDegreesAbc.CardMvPolynomialCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

namespace CardMvPolynomialCondition_3

theorem arithmeticBound (a b : ℤ) : intLogHeight (a * b) ≤ intLogHeight a + intLogHeight b := by
  unfold intLogHeight
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

theorem prodLeSum_2 {α : Type} (t : Finset α) (x : α → ℤ) : intLogHeight (∏ i ∈ t, x i) ≤ ∑ i ∈ t, intLogHeight (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [intLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (arithmeticBound _ _).trans (by linarith)

theorem totalDegreeBound_10 {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    supportSup w U ≤ U.totalDegree * B := by
  unfold supportSup
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

theorem powIdentity_111 (n k : ℕ) : (mvPolynomialSupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolynomialSupport]

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity
  rw [Nat.ceil_le, powIdentity_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem valuePos_74 (k : ℕ) (hk : 1 ≤ k) : 0 < mvPolynomialSupport_3 k ∧ mvPolynomialSupport_3 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6Impl : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold mvPolynomialSupport_3
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem valuePos_87 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (mvPolynomialSupport n k : ℝ) ∧ 1 / (mvPolynomialSupport n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8Impl : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [powIdentity_111]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8Impl⟩

theorem subgroupNonneg_3 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ subgroupInProof_14 n k := by
  have := valuePos_74 k hk
  have := valuePos_87 n k hk
  unfold subgroupInProof_14
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem subgroupLeMul (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have extInProof_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have hKneImpl : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have inlInr : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold subgroupInProof_14 mvPolynomialSupport_3 mvPolynomialSupport_2
    rw [powIdentity_111]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith

end CardMvPolynomialCondition_3

open CardMvPolynomialCondition_3 in
theorem logNonneg_4 : CardMvPolynomialCondition_3 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs AevalIdentitySubmoduleSystem J z ρ u g τ γ M hJImpl hC hM lamInProof_80
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hscImpl : (mvPolynomialSupport_2 k : ℝ) = 4 * k := by simp [mvPolynomialSupport_2]
  have hkH : (traceEqMul k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [traceEqMul]
  have hT0Impl := subgroupNonneg_3 n k hk
  have hT := subgroupLeMul n k hk hnk
  obtain ⟨he0, he1⟩ := valuePos_74 k hk
  obtain ⟨hr0, hr1⟩ := valuePos_87 n k hk
  have hOrderBound : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ inlSubgroup (s := s) n k τ u l ∧ inlSubgroup (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ∧ (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ≤ 1 / 4
      have realInProof_51 : (zilberPinkHeightsIdentity n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast powLePowRightLeTransLe n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hT0Impl, ?_⟩
      calc (zilberPinkHeightsIdentity n k τ l : ℝ) * subgroupInProof_14 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k :=
            mul_le_mul_of_nonneg_right realInProof_51 hT0Impl
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ subgroupInProof_14 n k ∧ subgroupInProof_14 n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 hT0Impl
      exact ⟨hT0Impl, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (mvPolynomialSupport_2 k : ℝ)) ∧ 1 / (4 * (mvPolynomialSupport_2 k : ℝ)) ≤ 1 / 4
        rw [hscImpl]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (supportSup (zilberPinkHeightsIdentity n k τ) (u j f) : ℝ) * subgroupInProof_14 n k ∧ (supportSup (zilberPinkHeightsIdentity n k τ) (u j f) : ℝ) * subgroupInProof_14 n k ≤ 1 / 4
        have hSupportSupLeMul : (supportSup (zilberPinkHeightsIdentity n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := totalDegreeBound_10 (zilberPinkHeightsIdentity n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => powLePowRightLeTransLe n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) hT0Impl, ?_⟩
        calc (supportSup (zilberPinkHeightsIdentity n k τ) (u j f) : ℝ) * subgroupInProof_14 n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * subgroupInProof_14 n k :=
              mul_le_mul_of_nonneg_right hSupportSupLeMul hT0Impl
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupInProof_14 n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) ∧ (1 / 4 + mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) ≤ 1 / 4
        rw [hscImpl]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) ∧
          (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) / (mvPolynomialSupport_2 k : ℝ) ≤ 1 / 4
        rw [hscImpl]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have hplImpl : ∀ j < s, (∀ f, g j f ≤ traceEqMul k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      intLogHeight (eval z (u j f)) ≤ (mvPolynomialSupport_2 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ inrAevalIff_2 k γ j ∧
      inrAevalIff_2 k γ j + 1 / (traceEqMul k : ℝ) ≤ ∑ f, g j f * (intLogHeight (eval z (u j f)) / (mvPolynomialSupport_2 k * J)) := by
    intro j hj
    obtain ⟨hf, hAevalEqPow, hValueNonneg_24, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hAevalEqPow, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold traceEqMul
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [hscImpl]
      have := mul_le_mul_of_nonneg_right hK hJImpl.le
      linarith [(hf f).2.2.2]
    · unfold inrAevalIff_2
      rw [hscImpl]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (intLogHeight (eval z (u j f)) / (mvPolynomialSupport_2 k * J)) =
          (∑ f, (g j f : ℝ) * (intLogHeight (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [hscImpl]
        ring
      rw [hsum]
      unfold inrAevalIff_2
      rw [hscImpl, hkH]
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, hplImpl, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have hprodImpl : intLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, intLogHeight (eval z (u j f)) :=
      (prodLeSum_2 _ _).trans (Finset.sum_le_sum fun j _ => prodLeSum_2 _ _)
    have hSumLeN : ∑ j : Fin s, ∑ f, intLogHeight (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have hcountImpl : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have hOneIdentity_17 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have hPowEqLeSelfPow_26 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have hPowEqPowLePowRight_141 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have hCardEqMulLeMulLeft : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK hOneIdentity_17 (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_26 hJImpl.le
    have hB := mul_le_mul_of_nonneg_right hCardEqMulLeMulLeft (by linarith : (0 : ℝ) ≤ J / 4)
    have hC0Impl : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) hJImpl.le
    have hMLeP := arithmeticBound M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [hkH, hscImpl]
    nlinarith

end Arithmetic.E.ConstantHAbcStatementCondition
