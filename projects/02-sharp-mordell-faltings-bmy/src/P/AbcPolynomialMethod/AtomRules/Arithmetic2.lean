import P.AbcPolynomialMethod.AtomRules.ComputableArithmeticCondition

namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

theorem arithmeticInProof_243 (h1 : ArithmeticRulesCondition) (h2 : ArithmeticRulesCondition_2) (h3 : PrimeCondition_15) (h4 : SumCondition_2) (h5 : SumCondition)
    (h6Impl : ArithmeticCondition_181) (h7 : ArithmeticCondition_141) (h8Impl : ArithmeticCondition_182) : Arithmetic.E.ConstantMConditionConstantMCondition := by
  intro RelAevalAllRelData FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolynomialIdentity_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := h7 T.k (RelAevalAllRelData (20 * T.k ^ 4)) (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJImpl M hM hMJ
  have hJ1 : ((FP (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJImpl
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicInProof_38 : Arithmetic.intLogHeight M ≤ ((2 * T.k * RelAevalAllRelData (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Impl)
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hy⟩ := hP T s (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) hT hτ injRingHom isCoprimeAlgebraMap_2 hPolynomialIdentity_3 hsN hmN J hJ1 M hM monicInProof_38
  have hIdealEqBy : 0 < J := h3 q J hq hJ0Impl hq2Impl
  refine ⟨q, hq, hMStrictBound, hq2Impl, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPolynomial, hEx, hU, hMinpolyIdentity_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBound_4, hkp, hDifferentiableOnEqPullIff⟩ :=
    h8Impl T.k (RelAevalAllRelData (20 * T.k ^ 4)) (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyIdentity_5 hCardEqLeAddRight
  refine ⟨p, hp, s.N * σ, hHkillMvPolynomial, hkp, hkN, hPowBound_4, fun y' hy' => ?_⟩
  obtain ⟨hAlgebraMapNeZero, hDepHalfPos⟩ := hs p W ζ σ E y' hEx hU hDifferentiableOnEqPullIff hCardEqLeAddRight
  have injectiveAlgebraMap_26 := hR y' hy'
  have hdpImpl := h2 T _ J q y e hT hIdealEqBy hV
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplImpl⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplImpl f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Impl, hC⟩ := h5 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBound := h6Impl T.k (RelAevalAllRelData (20 * T.k ^ 4)) (2 * T.k * RelAevalAllRelData (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgebraMapNeZero hC0Impl hC hValueNonneg_24 hKBound_4
  have hRelDepIdentity : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (RelAevalAllRelData (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : subalgebraMvPolynomial_2 r.S = 1 := rfl
  have ht := h4 r.pl (fun f => Arithmetic.intLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' f.P))
    (fun f => RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (G.subInProof_4 s ζ E σ y' r.S) (G.subInProof_4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapInProof p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * RelAevalAllRelData (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepIdentity (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplImpl f hf).2.2.1 (by have := (hplImpl f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplImpl f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBound)

end Arithmetic.E.AtomRulesTheory
