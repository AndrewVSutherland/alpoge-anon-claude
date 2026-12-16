import P.AbcPolynomialMethod.AtomRules.CardLeSelfPow
import P.AbcPolynomialMethod.ArtinHasseExponentials.AddBound
import P.AbcPolynomialMethod.TowerConstants.NumberFieldOrderReductionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem cardCondition_16 (depInProof_145 : NumberFieldOrderReductionCondition) {n a : ℕ} (hna : n ≤ a) :
    CardCondition_10 (maxConstantFamily n) n a (constantFamilyComparisonConstant_3 n a) := by
  rintro F _ _ T J hOverEqArithmetic h1 hτ rfl hι hJImpl
  have hk : 1 ≤ T.k := hOverEqArithmetic.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolynomialIdentity_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hOverEqArithmetic.ne hOverEqArithmetic.dep hι hna (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ :=
    eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderReductionHypotheses T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) := ⟨hOverEqArithmetic, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolynomialIdentity_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Impl : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hk0Impl h
    linarith [logNonneg_3 M]
  have monicInProof_38 : normFinrank M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Impl)
  obtain ⟨q, hq, hq2Impl, hy⟩ := depInProof_145 F T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hJImpl M hM monicInProof_38
  have hIdealEqBy : 0 < J := primeCondition q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, inrInl_55, symplecticGroupInProof_19, hU, hLinearIndependentGt, hMinpolyIdentity_5, hCardEqLeAddRight, hR⟩ :=
    hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyIdentity_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitInProof_37 inrInl_55, hkp, hkN, hPowBound_4, fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittVectorSubfieldCarrier p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => wittVectorIdentity_57 (hOverEqArithmetic.dep l').1 (hOverEqArithmetic.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hY0Impl : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqArithmetic.zero] at h
    simpa using h
  have hRelGtIdentity := relGt_4 L hH (iccMembership_7 hτ hIdealEqBy hV) ξ Z w σ _ hY0Impl (hR _ hYDvdQ)
  obtain ⟨hAlgebraMapNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupInProof_19 hU hLinearIndependentGt hDifferentiableOnEqPullIff hCardEqLeAddRight
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := filterInProof.ruleForAllData T hOverEqArithmetic (20 * T.k ^ 4) (by omega) r hr
  have hdpImpl := iccMembership_7 hτ hIdealEqBy hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ normFinrank (y r.z f.ϖ) / J * f.g ∧ normFinrank (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Impl, hC⟩ := sumCondition r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBound := eqZeroOrPos T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgebraMapNeZero hC0Impl hC hValueNonneg_24 hKBound_4
  have hRelDepIdentity : 0 < relDep_2 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * relDep_2 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : subalgebraMvPolynomial_2 r.S = 1 := rfl
  have ht := filterInProof.sumCondition_2 r.pl (fun f => normFinrank (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (subInProof_57 ξ Z w σ s _ r.S) (subInProof_57 ξ Z w σ s _ f.P))
    (fun f => RealValuedLattice.rel (subInProof_57 ξ Z w σ s _ r.S) (subInProof_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmoduleSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmoduleSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (subInProof_57 ξ Z w σ s _ r.S) (subInProof_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmoduleSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepIdentity (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplImpl f hf).2.2.1 (by have := (hplImpl f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplImpl f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (hRelGtIdentity r hr)
  exact ht.trans (add_le_add le_rfl hErrBound)

end Arithmetic.AllDegreesForm.KeepKeepData
