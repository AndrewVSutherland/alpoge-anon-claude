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
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial AbcPolynomialMethod Arithmetic.E Arithmetic.E.ConstantHAbcStatementCondition

variable [CardNatAbsCondition] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem maxInProof_98 (span : C2Impl) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : toAffinePoint_2 ι κ φ n s k) (he : 0 ≤ e)
    (completionIdentity : (2 * s + 8) * e ≤ intermediateFieldInProof_2 k s) (rbInProof : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) ≤ CardNatAbsCondition.sz k)
    (hF : ∀ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArithmeticBoundConditionCondition → (∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1) →
      RulesMaxIdentityCondition (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) e → PrimeZMODConditionCondition_2 (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) e J₀ Q) :
    PairwiseIsCoprimeCondition ι κ φ n s k (max J₀ ((Q + 1) * CardNatAbsCondition.sz k)) ((Q + 1) * CardNatAbsCondition.sz k) := by
  intro J pl w g τ γ M hJ' hτ hplImpl hM hMJ
  have hJ0Impl : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have hJImpl : (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
  have hs := hL.le
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ φ n s k hι hκ hφ hn hnk hL
  have hLeTransIdentity_20 : 1 ≤ CardNatAbsCondition.sz k := le_trans hk1Impl hk.le
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20) hJImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι φ s k hι hφ hk1Impl hs g τ γ (fun j f => intLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplImpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplImpl j hj).1 f).2.2.2]⟩, (hplImpl j hj).2.2.1, (hplImpl j hj).2.2.2⟩)
  have hM' : intLogHeight M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hF x (hwf x) (constantSizeCUnfold ι κ φ n s k x hk1Impl) (subgroupElim_5 hk1Impl he completionIdentity x) J hJ0Impl M hM hM'
  refine ⟨q, hq, hMStrictBound, hq2Impl, ?_⟩
  intro y ex ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPolynomial, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (hJInProof leTransMulNonneg ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x hJImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1⟩) hMStrictBound hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPolynomial, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivImpl⟩ := arithmeticInProof_68 ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  obtain ⟨len, bGt, rules⟩ := hThree _ hrep
  exact completionIdentityIntermediate_2 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, hdivImpl c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact hk1Impl) hkp hkN hPowBound_4 (fun _ _ => Int.ModEq.refl _) he completionIdentity rbInProof bGt
    (dq := fun i f => intLogHeight (w i f) / J) (fun _ _ => rfl) hG rules hA

end Arithmetic.ConstantTuple.RuleSystem

namespace Arithmetic.CurveHeights
open AbcPolynomialMethod

section
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E E.RuleSystemTransfer E.WidthExponentTheory

theorem maxIdentity_45 (T : FinDecDepRulesData) (maxIdentity : T.V → ℝ) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData) (m : ℕ) (J : ℝ) (hyp : AtomRulesTheory.OrderReductionHypotheses T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) (hJImpl : arithmeticInProof_7 T.n m ≤ J) :
    PrimeNeZeroCondition_39 T maxIdentity s m (arithmeticArithmetic m) J := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := G.nonempty_binaryGaussianModel
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := powBoundInProof_74 hyp
  have expIdentity : 10 ^ 6 * (maxInProof_2 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hMulLeQ
    have h₁ : maxInProof_2 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold maxInProof_2; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (maxInProof_2 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, elimInProof_170, hK, depth⟩ := maxUnfold T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [arithmeticInProof_7, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hJImpl)
  have hT : 10 ^ 6 * ((maxInProof_2 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ elimInProof_170
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 expIdentity)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := filterInProof_2.liouvilleInProof_18 varArithmetic T.n _ _ _ _ J t (containsSpecialLinearMax hT hK (logLeT_2 n0 hT hK depth)) hQ hMulLeQ elimInProof_170
  obtain ⟨S, num, factorialBound, sizes⟩ :=
    arithmeticCondition_10 @arithmeticInProof_60 d (DoubleFactorialPiLeFourTheory.degLog_2 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact preTol ⟨num, factorialBound, hQ, n0, hMulLeQ, elimInProof_170, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hJImpl) le_rfl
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

open ConstantTuple ConstantTuple.RuleSystem in
theorem maxArithmetic (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.PairwiseIsCoprimeCondition ι κ φ n s k (max (arithmeticInProof_7 n (arithmeticArithmetic_2 a s n k)) (arithmeticCurveHeights a s n k))
      (arithmeticCurveHeights a s n k) := by
  letI := RationalAbc.factorialBoundPowLePowRight a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have largeImpl : toAffinePoint_2 ι κ φ n s k :=
    RationalAbc.powBoundLeRfl hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (WittCoordinateVanishing.arithmeticExplicitInequalities (Fintype.card ι) n (intermediateFieldInProof_7 k s)) (arithmeticConstantTuple_2 (Fintype.card ι) n (intermediateFieldInProof_7 k s)))
  have four : 4 ≤ arithmeticInProof_27 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine maxInProof_98 (RationalAbc.primeMin a s n WittCoordinateVanishing.arithmeticInProof_46) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk largeImpl
    (by positivity) (completionIdentityLeSize hk hs) (numberFieldNonneg hk a s n)
    fun x wf hτ sp => maxIdentityArithmetic _ _ ((2 * s + 3) * a) (arithmeticInProof_27 s k) wf hτ ?_ four sp
  show Fintype.card (subgroupInProof ι κ φ s) ≤ _
  exact RationalAbc.cardLeAdd_5 hι hκ hφ ha

end Arithmetic.CurveHeights
