module
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2
public import P.GaloisPrimeEstimates.TruncatedTowers.MulLeDist
public import P.GaloisPrimeEstimates.TruncatedTowers.TowerConstantsLeMul
public import P.BoxTileEstimates.PrimePowerDigitExpansions.AddMulEdivLeftRhs
public import P.GaloisPrimeEstimates.TruncatedTowers.LeTransNotNonemptyIffEqEmpty
public import P.GaloisPrimeEstimates.TruncatedTowers.UnpairPairValuationIdentity
public import P.BoxTileEstimates.PrimePowerDigitExpansions.MulBound
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem spanEqZero_9 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ) :
    boxSum s (fun _ => (0 : X)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, RadialMetricAction.boxEqTop]

namespace PrimesSubmoduleZModTopData

theorem existsScTowerConstants (hR : PrimesCardCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc sc' : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (Lp : ℕ)
    (t : TowerConstantsImpl g Lp) (L : PrimesSubmoduleZModTopData) (G₀ e₀ ε₀ : ℝ), L.SignIdentityWittVectorCondition c sc' g t G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (L.N : ℝ) → (L.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β → sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < L.n →
    Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T →
    ∀ (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc'.ω (L.submoduleInProof_18 k) sc'.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc'.τ ε₀)
      (Jm : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc'.ω (L.M k) sc'.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k (X : MixedSampleSpace → ZMod (L.submoduleInProof_18 k)), IsUniformLocal X → radius ((submoduleSubmoduleZMod r k).Y X) ≤ 2 * √sc.T) →
    ∀ (n' : ℕ), L.n ≤ n' → n' ≤ 2 * L.b * L.n + L.b₀ → ∀ κ : ℝ, 0 ≤ κ → 16 * (L.n : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < L.n → -κ ≤ conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
          (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((Jm (L.n - k) k).Y (submoduleInProof_2 (L.M k) (L.factorialBound k)))) →
    conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
          (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ((Jm L.n 0).Y (submoduleInProof_2 (L.M 0) (L.factorialBound 0))) ≤ 1 / (2 * sc.T) := by
  obtain ⟨c₁, hbig⟩ := towerConstantsLeMul_2 hR
  obtain ⟨c₂, hsh⟩ := towerConstantsLeMul hR
  refine ⟨max (max c₁ c₂) 3, ?_⟩
  intro w sc sc' g Lp t L G₀ e₀ ε₀ hF hT' hN1 hN2 hβ heImpl hn0Impl hT submoduleSubmoduleZMod Jm hJImpl n' hn hk κ hκ hMulLeOne_3 hpos
  have hF₁ : L.SignIdentityWittVectorCondition c₁ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hF₂ : L.SignIdentityWittVectorCondition c₂ sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have arithmeticCondition_168 : L.SignIdentityWittVectorCondition 3 sc' g t G₀ e₀ ε₀ := hF.mono (by omega)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowEqLeTrans_22 : (100 : ℝ) ≤ sc'.T := sc'.tEqLeSelfPowLe
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have filterInProof_54 : 0 ≤ g.β := le_trans (by positivity) hβ
  have hq1Impl : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  obtain ⟨gc, Yc, hgcImpl, hYLePow, hLocGt⟩ := L.integralEqSum
  have hB := hbig w sc' g Lp t L G₀ e₀ ε₀ hF₁ submoduleSubmoduleZMod Jm
  have hS : ∀ j < L.N, dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • (gc j • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)))
      ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤
      2 * L.n * g.β / sc'.T + 20 * L.n * sc'.e * g.β := fun j hj =>
    hsh w sc' g Lp t (L.unpairPairValuationIdentity_2 j hj) G₀ e₀ ε₀ (hF₂.unpairPairValuationIdentity_2 j hj) submoduleSubmoduleZMod (gc j) (fun k hk => (hgcImpl j hj).1 k hk)
  have hu3 : sc'.T ^ 3 ≤ (L.u : ℝ) := arithmeticCondition_168.hCardBound_2
  have hValuationEqZeroLtIff_2 : (0 : ℝ) < L.u := lt_of_lt_of_le (by positivity) hu3
  have hx0 : 0 ≤ ((L.n : ℝ) + 2) / L.u := by positivity
  have hxTImpl : ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := by
    rw [div_le_iff₀ hValuationEqZeroLtIff_2]
    have h3 : (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 = sc'.T := by field_simp
    calc ((L.n : ℝ) + 2) ≤ sc'.T := hF.card_le
      _ = (sc'.T ^ 2)⁻¹ * sc'.T ^ 3 := h3.symm
      _ ≤ (sc'.T ^ 2)⁻¹ * L.u := mul_le_mul_of_nonneg_left hu3 (by positivity)
  have hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2 := by
    refine le_trans hxTImpl ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hLogBound_39 : 24 * (L.n : ℝ) ≤ sc.T := by
    have hLogEqBy_47 : (4 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      have h0 := (Real.exp_pos 1).le
      calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 4 := by gcongr
        _ ≤ 100 := by norm_num
    have logNumberField_4 : (4 : ℝ) ≤ L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
      have h1 : (100 : ℝ) ≤ (L.u : ℝ) := le_trans (by nlinarith) hu3
      have h2 : Real.log (L.u : ℝ) = L.b * Real.log ((L.q₀ : ℕ) : ℝ) := by
        simp [PrimesSubmoduleZModTopData.u, Real.log_pow]
      rw [← h2]
      exact le_trans hLogEqBy_47 (Real.log_le_log (by norm_num) h1)
    have hb0Impl : 6 * L.b * L.n ≤ 2 * L.b * L.n + L.b₀ := by nlinarith [L.hAddBound_2, L.hMulBound_13]
    have hlq : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_nonneg hq1Impl
    have h1 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) =
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := Real.log_pow _ _
    have h2 : ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) ≤
        ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hb0Impl) hlq
    have h3 : 24 * (L.n : ℝ) ≤ ((6 * L.b * L.n : ℕ) : ℝ) * Real.log ((L.q₀ : ℕ) : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left logNumberField_4 (by positivity : (0 : ℝ) ≤ 6 * L.n)
      nlinarith
    linarith
  have ncardInProof_5 : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc'.T := le_trans hT hTT'
  have hcop := matrixLeToNNReal w sc' g t L submoduleSubmoduleZMod Jm hn hk hn0Impl gc Yc hLocGt
    (fun j hj => hYLePow.1.comp fun x => x ⟨j, hj⟩) hκ hB hS hpos ncardInProof_5 hu
  have hq : (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n) =
      (L.q₀ : ℕ) ^ (n' - L.n) * (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n') := by
    rw [← pow_add]; congr 1; omega
  have hY' : IsUniformLocal fun ω (j : Fin L.N) => ((((Yc j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) :=
    hYLePow.comp (equivSubtypeEquivRightGt fun _ => zModGt_13 hq)
  have hCardIdentity_32 : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
    rw [ZMod.card]
    refine le_trans ?_ hT
    push_cast
    exact Real.log_le_log (pow_pos (by linarith) _) (pow_le_pow_right₀ hq1Impl (by omega))
  have hvol : (w.A.pl L.q₀).integralIdentity ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) = 0 :=
    ((w.A.pl L.q₀).integralIdentityIdentity _ 0).2.1
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have hSubMemPow : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hsum := mulLeDist w _ hvol (fun (j : Fin L.N) ω => ((((Yc j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ)) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) hY' (by positivity) hCardIdentity_32 hε hSubMemPow
    (fun j => hcop j j.2)
  have hX : radius (L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) ≤ L.n * (2 * √sc.T) := by
    unfold PrimesSubmoduleZModTopData.toAffinePoint_7
    have h0 := spanEqZero_9 (X := w.A.M.F) (Finset.range L.n)
    calc radius (boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (L.X k))
        = dist (boxSum (Finset.range L.n) fun k => (submoduleSubmoduleZMod (L.n - k) k).Y (L.X k))
            (boxSum (Finset.range L.n) fun _ => (0 : w.A.M.F)) := by rw [h0]; rfl
      _ ≤ ∑ k ∈ Finset.range L.n, dist ((submoduleSubmoduleZMod (L.n - k) k).Y (L.X k)) 0 := distBound_7 _ _ _
      _ ≤ ∑ _k ∈ Finset.range L.n, 2 * √sc.T :=
          Finset.sum_le_sum fun k hk => hJImpl _ _ _ (L.valuationIdentityEvalAddMonoidHom (Finset.mem_range.1 hk))
      _ = L.n * (2 * √sc.T) := by simp
  have hD : dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) L2Point.o ≤
      g.β * radius (L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) := by
    rw [(w.A.pl L.q₀).distIdentity_5]
    calc radius (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod).shiftByNegFirstMoment
        ≤ radius (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) := L2Filtration.rBound_2 (w.A.pl L.q₀).totalRank_eq_one _
      _ = g.β * radius (L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) := by
          rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ filterInProof_54]
  have hScEqBy_6 : binEntropyBound (((L.n : ℝ) + 2) / L.u) sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hScEqLeTrans_2 : sc.T ^ 12 ≤ sc'.T ^ 2 := by
      rw [hT', ← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    apply mulBoundInProof_9 hx0 (by positivity) hu
    · calc ((L.n : ℝ) + 2) / L.u ≤ (sc'.T ^ 2)⁻¹ := hxTImpl
        _ ≤ (sc.T ^ 12)⁻¹ := inv_anti₀ (by positivity) hScEqLeTrans_2
        _ ≤ 2 * ((sc.T ^ 3)⁻¹) ^ 4 := by
            rw [inv_pow, ← pow_mul]
            have : (0 : ℝ) ≤ (sc.T ^ 12)⁻¹ := by positivity
            linarith
    · apply mulBoundInProof_44 hx0 (by positivity)
      have := mul_le_mul_of_nonneg_right hxTImpl (sq_nonneg sc'.T)
      rwa [inv_mul_cancel₀ (by positivity)] at this
  have hF0 : 0 ≤ binEntropyBound (((L.n : ℝ) + 2) / L.u) sc'.T := Real.sqrt_nonneg _
  exact mulBoundInProof_124 hTBound_2 hT' hN1 hN2 hβ heImpl (Nat.cast_nonneg _) hLogBound_39 hMulLeOne_3 hF0 hScEqBy_6 dist_nonneg hX dist_nonneg hD
    le_rfl le_rfl hsum

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
