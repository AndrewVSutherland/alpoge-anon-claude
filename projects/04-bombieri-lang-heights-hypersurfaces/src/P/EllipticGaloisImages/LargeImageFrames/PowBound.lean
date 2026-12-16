module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.QExpansionPrinciple.AlgebraMapJInv
public import P.EllipticGaloisImages.LargeImageFrames.RangeNatDegree
public import P.EllipticGaloisImages.LargeImageFrames.SubStrictBound
public import P.EllipticGaloisImages.LargeImageFrames.ZModEqMatrix
public import P.EllipticGaloisImages.LargeImageFrames.DistLeMvPolynomial
public import P.EllipticGaloisImages.LargeImageFrames.MLeAdd
public import P.EllipticGaloisImages.LargeImageFrames.ContinuousAtMemRingHom
public import P.EllipticGaloisImages.LargeImageFrames.PowBound3

@[expose] public section

namespace Corollaries.LargeModPImage


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma castIdentity_2 {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma zModEqOne_24 {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma zModEqOne_26 {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← castIdentity_2, ← castIdentity_2, inv_mul_cancel, mul_inv_cancel, zModEqOne_24]
  exact ⟨rfl, rfl⟩

private lemma detIdentity_5 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma matrixIdentity_1344 (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma distIdentity_181 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [matrixIdentity_1344 γ x, matrixIdentity_1344 γ y]
  exact dist_smul _ _ _

private lemma analyticAtUpperHalfPlane {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def subringMvPolynomial_8 {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma coeffIff_31 {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ subringMvPolynomial_8 v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma mvPolynomialLeOne_27 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ subringMvPolynomial_8 v := fun a ha =>
    coeffIff_31.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ subringMvPolynomial_8 v := fun k =>
    Subring.add_mem _ (coeffIff_31.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      subringMvPolynomial_8 v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact coeffIff_31.1 hmem e

end Helpers

theorem powBoundInProof_724 {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ subringInProof_6 p, x ∈ K)
    (valuationInProof_87 : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (htrImpl : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (hMulLeAdd : modularFormDiscriminant τ₀ ∈ K) (hj₁ : modularFormDiscriminant τ₁ ∈ K) (h0 : modularFormDiscriminant τ₁ ≠ 0)
    (h1728 : modularFormDiscriminant τ₁ ≠ 1728) (hu : v' ⟨_, hMulLeAdd⟩ = 1) (hu' : v' (⟨_, hMulLeAdd⟩ - 1728) = 1)
    (stepCondition_30 : ∀ k a, periodPair_2 k p a τ₀ ∈ K) (latticeInProof_19 : ∀ k a, periodPair_2 k p a τ₁ ∈ K)
    (hmatchImpl : ∀ a, a ≠ 0 → v' (⟨_, latticeInProof_19 0 (S.mulVec a)⟩ - ⟨_, stepCondition_30 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (aevalInProof_80 : v' (⟨_, hj₁⟩ - ⟨_, hMulLeAdd⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (nhdsInProof : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have withTopInProof_6 : PrimeZModCondition_2 := cardCondition_4.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := zModEqMatrix_2 hp' ψ S hS htrImpl
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    subStrictBound_4 hp' K v' hcyc valuationInProof_87 τ₀ hMulLeAdd hu hu' stepCondition_30 (N * s.card)
  have hmdImpl : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [castIdentity_2, castIdentity_2, hδ, mul_one, (zModEqOne_26 γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), MDiffHasSumCondition p B (fun z => T₂ (δ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1 := by
    intro δ
    obtain ⟨B, φ, h, hφ⟩ := he₁ (γ⁻¹ * δ)
    refine ⟨B, φ, ?_, hφ⟩
    have e : (fun z => T₂ (δ • z)) = fun z => T₁ ((γ⁻¹ * δ) • z) :=
      funext fun z => by simp [hT₂, mul_smul]
    rw [e]
    exact h
  have hv₂ : ∀ δ : SL(2, ℤ), (∀ δ' : SL(2, ℤ), δ'.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ' • (γ • τ₀) ≠ δ • (γ • τ₀)) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (δ • (γ • τ₀)) ≤ ε → ‖T₂ z‖ ≤ C * ε ^ (N * s.card) := by
    intro δ hδ
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' hZmultiples_3 heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [castIdentity_2, castIdentity_2, hZmultiples_3, mul_one, (zModEqOne_26 γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], distIdentity_181]
    exact hz
  obtain ⟨hOfComplex_11, hOfComplex_6⟩ := hu₁ τ₀ fun a _ => ⟨stepCondition_30 0 a, stepCondition_30 0 a, by simp⟩
  have hPowEqMatrix : ∀ a, periodPair_2 0 p a (γ⁻¹ • τ₁) = periodPair_2 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← withTopInProof_6 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨hOfComplex_9, hOfComplex_8⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(hPowEqMatrix a).symm ▸ latticeInProof_19 0 (S.mulVec a), stepCondition_30 0 a, ?_⟩
    have e : (⟨periodPair_2 0 p a (γ⁻¹ • τ₁), (hPowEqMatrix a).symm ▸ latticeInProof_19 0 (S.mulVec a)⟩ : K) =
        ⟨_, latticeInProof_19 0 (S.mulVec a)⟩ := Subtype.ext (hPowEqMatrix a)
    rw [e]
    exact hmatchImpl a ha
  have hs' : ∀ X ∈ s, ZModDetCondition ψ X ∧ NullCondition X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, isMaximalInProof_12, hQi, hIsOpenEqErase, hOfComplex_12, ⟨k₀, hk₀⟩, iteratedDerivInProof_2⟩ :=
    distLeMvPolynomial hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hOfComplex_4 : modularFormDiscriminant τ₀ ≠ 0 := fun h => by
    have e : (⟨_, hMulLeAdd⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have hOfComplex_5 : modularFormDiscriminant τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, hMulLeAdd⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, hMulLeAdd⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    mvPolynomialLeOne_27 v' _ hu.le (Q.coeff i) (hQi i) m
  have hlowImpl : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, hMulLeAdd⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact mLeAdd_5 (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, hMulLeAdd⟩) rfl
      (modularFormDenomEq γ τ₀).symm ⟨hOfComplex_4, hOfComplex_5⟩ ⟨by rwa [modularFormDenomEq], by rwa [modularFormDenomEq]⟩ _ (hIsOpenEqErase i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := iteratedDerivInProof_2 k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have hdetImpl : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, detIdentity_5, detIdentity_5, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.continuousPlaceEq ψ g 1 τ₀ (h • w) hψ).2, ← (hR.continuousPlaceEq ψ' 1 h τ₀ w hdetImpl).1, hψ',
        ← mul_assoc, (zModEqOne_26 h).2, one_mul]
    have hfunImpl : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, hordImpl⟩ := hle ψ' hdetImpl
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (analyticAtUpperHalfPlane (f := fun w => T₁ ((γ⁻¹ * h) • w)) (hmdImpl _) τ₁)
    rw [hfunImpl]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact hordImpl.trans le_self_add
  have hContinuousAtIdentity_3 : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (analyticAtUpperHalfPlane (hmdImpl γ⁻¹) τ₁).continuousAt
  have hOfComplexEqOfComplexApply : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with hHImpl
  have hContinuousAtEqContinuousAtConst_2 : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hContinuousAtIdentity_3
  have hNhds_2 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ₁) ^ e * H' z :=
    nhdsInProof.mono fun z hz => by
      simp only [hHImpl]
      rw [hk₀, hz]
      ring
  have hByIdentity_152 : H' τ₁ ∈ K := by
    simp only [hHImpl, hOfComplexEqOfComplexApply]
    exact mul_mem (mul_mem hHK hOfComplex_11) hOfComplex_9
  obtain ⟨hdivImpl, oneLeExpExp⟩ := continuousAtMemRingHom Q isMaximalInProof_12 F hOfComplex_12 τ₀ τ₁ ⟨_, hMulLeAdd⟩ ⟨_, hj₁⟩
    rfl rfl h0 h1728 e hF
  have hSphereMembership := powBoundInProof_423 v' Q isMaximalInProof_12 ⟨_, hMulLeAdd⟩ ⟨_, hMulLeAdd⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε hSubMemPow (by rw [sub_self, map_zero]; exact zero_le) aevalInProof_80 hint hlowImpl
    hdivImpl _ (oneLeExpExp k₀ H' hContinuousAtEqContinuousAtConst_2 hNhds_2 hByIdentity_152)
  have hyv : (⟨H' τ₁, hByIdentity_152⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, hOfComplex_11⟩ * ⟨_, hOfComplex_9⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [hHImpl, hOfComplexEqOfComplexApply])
  rw [hyv, map_mul, map_mul, hOfComplex_6, hOfComplex_8, mul_one, mul_one] at hSphereMembership
  refine hSphereMembership.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end Corollaries.LargeModPImage
