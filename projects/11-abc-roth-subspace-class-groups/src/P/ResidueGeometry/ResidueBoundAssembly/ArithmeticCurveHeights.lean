import P.AbcPolynomialMethod.TowerConstants.UniformPrimeVanishingOfLiftingInputs
import P.AbcPolynomialMethod.GradedOperatorSlices.PrimeConditionDepCoeff
import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic

namespace Arithmetic.CurveHeights
def arithmeticArithmetic (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def arithmeticArithmetic_3 (c n E k : ℕ) : ℕ := (k + 1) * AbcPolynomialMethod.logSqrtLog c n E ^ 2
def arithmeticArithmetic_2 (a s n k : ℕ) : ℕ :=
  arithmeticArithmetic_3 ((2 * s + 3) * a) n (AbcPolynomialMethod.arithmeticInProof_27 s k) (RationalAbc.towerConstantsSize_2 a s n k)
def arithmeticCurveHeights (a s n k : ℕ) : ℕ := (arithmeticArithmetic (arithmeticArithmetic_2 a s n k) + 1) * RationalAbc.towerConstantsSize_2 a s n k
end Arithmetic.CurveHeights

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.CurveHeights
open AbcPolynomialMethod

section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E E.WidthExponentTheory

theorem maxIdentity_45 (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (J : ℝ) (hyp : AtomRulesTheory.OrderReductionHypotheses T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) (hJImpl : arithmeticInProof_7 T.n m ≤ J) :
    PrimeNeZeroCondition_39 T maxIdentity s m (arithmeticArithmetic m) J :=
  maxIdentity_39 maxUnfold (arithmeticCondition_10 @arithmeticInProof_60) hyp hl hJImpl le_rfl
end

section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E

theorem maxIdentityArithmetic (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ) (c E : ℕ) (wf : T.ArithmeticBoundConditionCondition) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : RulesMaxIdentityCondition T maxIdentity (1 / E)) :
    PrimeZMODConditionCondition_2 T maxIdentity (1 / E) (arithmeticInProof_7 T.n (arithmeticArithmetic_3 c T.n E T.k)) (arithmeticArithmetic (arithmeticArithmetic_3 c T.n E T.k)) := by
  intro J hJImpl M hM hMJ
  obtain ⟨s, sAImpl, hBGtDep, spanToList, sF, bGt⟩ := primeConditionDepCoeff T.dep T.n c E wf.ne wf.dep hc hE
  have FrameCondition_2 : 4 ≤ logSqrtLog c T.n E := by
    have pos : 0 < logSqrtLog c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold arithmeticArithmetic_3 at hJImpl ⊢
  generalize logSqrtLog c T.n E = F at *
  have SubPairwiseCondition : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have heImpl : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) SubPairwiseCondition
  generalize (1 : ℝ) / E = e at *
  have mvPolynomialInProof : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hFrameConditionIdentity : (4 : ℝ) ≤ F := by exact_mod_cast FrameCondition_2
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have instFintypeInProof : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have subringInProof_4 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have J0Impl : 0 ≤ J := (Nat.cast_nonneg _).trans hJImpl
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hy⟩ :=
    maxIdentity_45 (rulesInProof_4 e T) (fun v => (1 - e) * maxIdentity v - e) s ((T.k + 1) * F ^ 2) J
    ⟨rulesInProof_7 wf he heImpl sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), sAImpl.trans subringInProof_4, hBGtDep, spanToList,
      sF.trans (mul_le_mul_of_nonneg_right subringInProof_4 s.valuePos_7.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact mulNonneg_2 he heImpl (sp r hr).1 (sp r hr).2.1)
    hJImpl M hM (hMJ.trans (mul_le_mul_of_nonneg_right (by linarith) J0Impl))
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hPDvdM, ex, un, hMem_34, hRules_3, rules⟩ := hy y a (rulesInProof_5 hV)
  have σ1 : 1 ≤ σ := by linarith
  have inlInr_2 := s.valuePos_7
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ hMem_34) inlInr_2.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) spanToList
  refine ⟨p, hp, (1 - e) * (s.N * σ), hPDvdM, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hMem_34).trans ((le_self_pow₀ σ1 (by norm_num)).trans hRules_3)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hRules_3
  · have law := bGt p W ζ σ X y' T.k wf.card.2.2 ex un hMem_34 hRules_3
    refine ⟨_, law, maxIdentityGtLen he heImpl (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) mvPolynomialInProof, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end Arithmetic.CurveHeights
