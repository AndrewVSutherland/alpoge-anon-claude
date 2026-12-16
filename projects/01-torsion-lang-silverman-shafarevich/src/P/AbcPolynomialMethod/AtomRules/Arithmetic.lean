import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem orderReductionHypothesesLeTrans (hR : ArithmeticOrderReductionHypotheses) (hCardLeR : ArithmeticOrderReductionHypotheses_3) (hZImpl : ArithmeticZModCondition) (hW1Impl : ArithmeticRulesCondition) (hD : ArithmeticRulesCondition_2)
    (hJpImpl : PrimeCondition_15) (h5 : SumCondition) (sumCondition_5 : SumCondition_3) (hE : ArithmeticCondition_174) : ArithmeticConditionArithmetic := by
  intro F hF T s m hT hτ injRingHom hA hε hN hmN J hJImpl M hM hMJ
  have hH : OrderReductionHypotheses T s m := ⟨hT, hτ, injRingHom, hA, hε, hN, hmN⟩
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJImpl
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hqyImpl⟩ := hF T s m hT hτ injRingHom hA hε hN hmN J hJImpl M hM hMJ
  have hIdealEqBy : 0 < J := hJpImpl q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := hZImpl T _ J q y e p y' hT hV hy'
  have hrd := hCardLeR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdpImpl := hD T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := hW1Impl T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Impl, hC⟩ := h5 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Impl⟩ := hrd r hr
  have ht := sumCondition_5 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RealValuedLattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RealValuedLattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2Impl hrule
  have he := hE T.k m _ r.γ s.N hk injRingHom hmN hC0Impl hC hValueNonneg_24 hKBound_4
  exact ht.trans (add_le_add le_rfl he)

theorem arithmeticInProof_231 (h1a : ArithmeticOrderReductionHypotheses_7) (h1b : ArithmeticRulesCondition_3) (h2aImpl : ArithmeticOrderReductionHypotheses_5) (h2b : ArithmeticOrderReductionHypotheses_4) (h2InProof_4 : ArithmeticOrderReductionHypotheses_6) (h2InProof_3 : ArithmeticLatticeCondition_3)
    (h2InProof_5 : ArithmeticLatticeCondition) (h2f : ArithmeticLatticeCondition_2) (h3a : ArithmeticRelativeInequalityAt) (h3bImpl : ArithmeticCondition_169) (lamInProof_86 : ArithmeticOrderReductionHypotheses_8) (lamInProof_87 : ArithmeticOrderReductionHypotheses_9) (lamInProof_97 : ArithmeticCondition_189) (lamInProof_94 : ArithmeticPrimeCondition_2)
    (lamInProof_96 : ArithmeticZModCondition) (lamInProof_100 : ArithmeticCondition_146) (mvPowerSeries_50 : LatticeRelCondition) (mvPowerSeries_48 : SumCondition_4) (sumCondition_6 : SumCondition_3) (arithmeticCondition_178 : ArithmeticCondition_174)
    (hW1Impl : ArithmeticRulesCondition) (hD : ArithmeticRulesCondition_2) (hJpImpl : PrimeCondition_15) (h5 : SumCondition) : ArithmeticConditionArithmetic :=
  have hIntegrableOnEqBy := h3bImpl h3a
  have hOneIdentity_19 := lamInProof_86 hIntegrableOnEqBy h2aImpl h2InProof_4 h2b h1a h1b hW1Impl
  have hPl := lamInProof_87 hIntegrableOnEqBy hOneIdentity_19 h2b h2InProof_4 h1a h1b hW1Impl h2f
  have isOpenInProof_31 := lamInProof_100 h1a h2b h2InProof_4 h1b hW1Impl
  orderReductionHypothesesLeTrans (lamInProof_97 hPl h3a h2b h2InProof_4 h1a h2InProof_3 h2InProof_5 h1b hW1Impl h2f) (mvPowerSeries_48 lamInProof_94 isOpenInProof_31 mvPowerSeries_50) lamInProof_96 hW1Impl hD hJpImpl h5 sumCondition_6 arithmeticCondition_178

end Arithmetic.E.AtomRulesTheory
