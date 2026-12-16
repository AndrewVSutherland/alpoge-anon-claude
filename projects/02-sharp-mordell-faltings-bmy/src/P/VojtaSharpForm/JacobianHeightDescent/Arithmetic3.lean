module
public import P.VojtaSharpForm.JacobianHeightDescent.GermDerivation

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

private theorem powBoundInProof_1543 (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2

private theorem dimBound_37 {a b k l : ℕ} (hab : a ≤ b) (existsDenCast : k ≤ l) : dimInProof a k ≤ dimInProof b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) existsDenCast

private theorem dimPos (a k : ℕ) : 0 < dimInProof a k := by
  unfold dimInProof
  exact pow_pos (by omega) k

private theorem aLeDim {a k : ℕ} (hk : 0 < k) : a ≤ dimInProof a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _

private theorem logBound_6 {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]

private theorem unfoldGerm {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.GermCondition_3 f v u G) : 𝒢.GermCondition_3 f v u G' := by
  unfold Germ.GermCondition_3 ComputableFactorialCondition at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩

theorem arithmeticInProof_160 : SubmoduleConditionCondition_41 := by
  intro matrixCondition_92 hExpGt updateInProof_19 skelInProof_3 germInProof_22 emptyInProof_14 𝒢 s a k X L J ι _ f hs hk hka hTypeInProof_9 primeCharP overIndep_2
  obtain ⟨hM, -⟩ := skelInProof_3
  have hsa : 𝒢.s ≤ a := hTypeInProof_9.1
  have hALeL : a ≤ L := hTypeInProof_9.2.1
  have hL : 0 < L := hTypeInProof_9.2.2.1
  have hX : 2 ≤ X := hTypeInProof_9.2.2.2.1
  have hLeRflIdentity_41 : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have hLeRflIdentity_50 : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have hLogEqLeRfl : up s (up s a) ≤ logInProof_15 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have hLogIdentity_284 : logInProof_15 s (up s (up s a)) ≤ logInProof_15 s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have hFinInfEqLeRfl_3 : 0 < finInf s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have hFinInfEqLeRfl : finInf s (up s a) ≤ finInf s (up s (up s a)) := (hM s s _ _ le_rfl hLeRflIdentity_50).2.2.2.2.2
  have hLeRflIdentity_26 : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have hLogNonneg_2 : dimInProof (up s a) 10 ≤ dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 :=
    dimBound_37 (hLeRflIdentity_50.trans (hLogEqLeRfl.trans hLogIdentity_284)) (by norm_num)
  have hFinInfIdentity_5 : finInf (s + 1) a =
      (dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a))) ^ (2 * s + 6) := by
    rw [finInf]
  have hcpos : 0 < dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 := dimPos _ _
  have hDimIdentity_19 : dimInProof (up s a) 10 ≤ dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) :=
    calc dimInProof (up s a) 10 ≤ dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 := hLogNonneg_2
      _ ≤ dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) := Nat.le_mul_of_pos_right _ hFinInfEqLeRfl_3
  have hFinInfIdentity_4 : finInf s (up s a) ≤ dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) :=
    calc finInf s (up s a) ≤ finInf s (up s (up s a)) := hFinInfEqLeRfl
      _ ≤ dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) := Nat.mul_pos hcpos hFinInfEqLeRfl_3
  generalize hA : dimInProof (logInProof_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) = A at hFinInfIdentity_5 hDimIdentity_19 hFinInfIdentity_4 hA1
  have haAImpl : up s a ≤ A := (aLeDim (by norm_num)).trans hDimIdentity_19
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have hPowIdentity_673 : up s a ≤ A ^ 3 * L :=
    haAImpl.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have hFinInfIdentity_3 : 𝒢.DisjointSubgroupEquivCondition a X L (finInf (s + 1) a * L) J := hTypeInProof_9
  have hEmpty_3 := (updateInProof_19 ℚ 𝒢 a X L).2.2.2.2.2.2 _ J hFinInfIdentity_3
  have hPowEqBy_443 : 𝒢.DisjointSubgroupEquivCondition (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (hEmpty_3.2 (up s a) (A ^ 3 * L) _ (hsa.trans hLeRflIdentity_41) hPowIdentity_673 (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [hFinInfIdentity_5, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hspanImpl : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(updateInProof_19 ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htargetInProof_2 := (updateInProof_19 ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have hDerivationEqBy : 𝒢.LinearIndependentRowCondition a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨primeCharP.1.1, fun l => ⟨(updateInProof_19 ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (primeCharP.1.2 l).1,
      (primeCharP.1.2 l).2⟩⟩, primeCharP.2⟩, overIndep_2, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => hspanImpl _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact htargetInProof_2.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact htargetInProof_2.1.2 x i
      · exact x.elim
  have hQ : 𝒢.GermCondition_3 f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.mvPolynomialIffEval (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = matrixEmpty ι := Matrix.ext fun e _ => e.elim
    unfold Germ.GermCondition_3
    rw [hrows]
    exact (matrixCondition_92.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hJb := hEmpty_3.1
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have hJ0Impl : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hJb
  have hpowImpl : 4 * a ^ 2 ≤ 2 ^ size (finInf (s + 1) a * L) := by
    have hFinInfEqLeRfl_2 : 0 < finInf (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have hFinInfEqLeMulOfPosLeft : a ≤ finInf (s + 1) a * L := hALeL.trans (Nat.le_mul_of_pos_left _ hFinInfEqLeRfl_2)
    have h2 : a ≤ 2 ^ (finInf (s + 1) a * L) := hFinInfEqLeMulOfPosLeft.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (powBoundInProof_1543 a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have hLogEqBy_52 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have differentiableOnEqExp : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ hkInProof]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) hLogEqBy_52 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (finInf (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast hpowImpl) hLogEqLogLeLog (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := hJb
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with expInProof_162
  have ht0Impl : 0 ≤ J / k := div_nonneg hJ0Impl hkInProof.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [expInProof_162, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact logBound_6 hs0 ht0Impl differentiableOnEqExp
  have hValueNonneg_23 : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) ht0Impl
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) ht0Impl
    linarith only [h1, h2, hΛ]
  have hJBound_5 : -J ≤ Λ := by linarith only [hValueNonneg_23, hJ0Impl]
  rcases hExpGt ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval 𝒢.D f) (Real.exp (-Λ)) (fun l => (primeCharP.1.2 l).2) overIndep_2
    (Real.exp_pos _) with modMonomialInProof | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', hFHr, hInlEqBy_4, hHr_4⟩ :=
      germInProof_22 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka hLeRflIdentity_26 hDimIdentity_19 hPowEqBy_443 hDerivationEqBy le_rfl hQ
        hJBound_5 modMonomialInProof
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := hFHr.1
    have hEmpty_2 : up s a ≤ L' := hFHr.2.1
    have hL' : 0 < L' := hFHr.2.2.1
    have hFinInfIdentity : 𝒢'.DisjointSubgroupEquivCondition (up s a) X' L' (finInf s (up s a) * L') J :=
      (((updateInProof_19 ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J hFHr).2 (up s a) L' _ hs' hEmpty_2 hL').1
        (Nat.mul_le_mul_right _ hFinInfIdentity_4)
    refine emptyInProof_14 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans hLeRflIdentity_41) hFinInfIdentity
      hInlEqBy_4 (unfoldGerm ?_ hHr_4)
    rw [min_eq_left (le_mul_of_one_le_left hValueNonneg_23 hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [expInProof_162]
    ring

end Arithmetic.V.SharpForm
