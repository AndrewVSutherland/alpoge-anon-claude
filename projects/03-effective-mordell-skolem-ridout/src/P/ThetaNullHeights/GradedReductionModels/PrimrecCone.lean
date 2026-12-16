module
public import P.ThetaNullHeights.GradedReductionModels.LeMaxLeftTransLt
public import P.ThetaNullHeights.SiegelMatrices.ConeHomogeneous
public import P.ThetaIntegralModels.UniformCechExactness.TwistRankZero
public import P.ThetaNullHeights.GradedReductionModels.NotCone
public import P.ThetaNullHeights.GradedReductionModels.ConeCondition2
public import P.ThetaNullHeights.PDerivationLifts.LinearMapKer
public import P.ThetaNullHeights.GradedReductionModels.SupportFinsupp
public import P.ThetaNullHeights.GradedReductionModels.AlgHomCoeToRingHom
public import P.ThetaNullHeights.GradedReductionModels.MvPolynomialPolynomial
public import P.ThetaNullHeights.GradedReductionModels.OutPrime
public import P.ThetaNullHeights.GradedReductionModels.HzeroInr
public import P.ThetaNullHeights.GradedReductionModels.InlCoeff
public import P.ThetaNullHeights.GradedReductionModels.RootCastRingHom

@[expose] public section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial PDerivationLifts

def maxInProof_93 (s p₁ b : ℕ) : ℕ → ℕ := fun _ => maxInProof_57 p₁ b s

theorem primrecGtMax :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => maxInProof_93 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrecGt_3.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem computableGtMax_7 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => maxInProof_93 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrecGtMax.to_comp

theorem sumLeCardNsmulMulLeMulRight_2 {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.PolynomialMvPolynomialCondition_15 (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem outPrimeSupportFinsupp : ConePrimeCondition_9 :=
  outPrime_31 supportFinsupp algHomCoeToRingHom

theorem hzeroInr_3 : ConePrimeCondition_15 := hzeroInr_2 mvPolynomialPolynomial_12

theorem inlCoeff_6 : ConePrimeCondition_12 := inlCoeff_2 linearMapKer_4

theorem coneConditionMax_3 : ConeCondition_13 maxInProof_11 :=
  rootLeMaxLeft hformSupport rootCastRingHom outPrimeSupportFinsupp hzeroInr_3
    inlCoeff_6

theorem coneConditionMax_4 : ConeCondition_11 maxInProof_57 :=
  coneConditionMax_2 coneConditionMax_3

theorem coneConditionMax : ConeCondition_15 maxInProof_11 :=
  leMaxLeftTransLt outPrimeSupportFinsupp hzeroInr_3 inlCoeff_6

theorem maxInProof_87 (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.RootMvPolynomialCondition_2 g e b p₁) : 𝒞.PrimeSubfieldCondition_5 g e b (maxInProof_93 s p₁ b) :=
  coneConditionMax_3 𝒞 g e b b p₁ (s * s) hg hA
    (sumLeCardNsmulMulLeMulRight_2 hη hq) le_rfl (.inl rfl)

theorem mulGtMax {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.RootMvPolynomialCondition_2 g (g * arithmeticAbelianHeights_2 g - 2) b p₁) (hc : 𝒞.PolynomialMvPolynomialCondition_15 c)
    (hb : b ≤ b') : 𝒞.PrimeSubfieldCondition_5 g (g * arithmeticAbelianHeights_2 g - 2) b' fun _ => maxInProof_11 p₁ b' c :=
  coneConditionMax_3 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (gLtMul hg)))

theorem mulGtMax_2 {𝒞 : Cone} (E : 𝒞.ConeIdealMvPolynomialData)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (hsatImpl : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.coneImpl.RootMvPolynomialCondition_2 g (g * arithmeticAbelianHeights_2 g - 2) b p₁) (hs : 𝒞.CardEqnCondition s)
    (hb : b ≤ b') :
    𝒞.PrimeSubfieldCondition_5 g (g * arithmeticAbelianHeights_2 g - 2) b' fun _ => maxInProof_57 (max p₁ N) b' s := by
  refine hpTransLt (fun _ => ?_) (maxGt_7 E hN hsatImpl hΔ
    (mulGtMax hg hA
      (coneInProof_34 E (sumLeCardNsmulMulLeMulRight hs)) hb))
  unfold maxInProof_57 maxInProof_11
  omega

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
