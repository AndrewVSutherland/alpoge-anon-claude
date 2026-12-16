import P.AbcPolynomialMethod.EffectiveAlgebraBounds.MvPolynomial2
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps
open Fintype (card)

open DegreeDerivativeLtTotalDegreeLeOfTheory in
theorem coverInverse : MonotoneConditionCondition_2 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      maximalIdealValuation_2 hind hx0
    hnd hEvalDerivationEqZero hminImpl hHrest hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := mvPolynomialInProof_13 c' x θ with hValuePos_4
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hk0Impl, hNatAbs_2, hk2Impl⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := evalDerivationNeZero c' t ϑ maximalIdealValuation_2 hEvalDerivationEqZero hminImpl
  let N₁ := 10 * (g + 1) ^ 2
  let ArithmeticSubmoduleMatrixCondition : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded N₁ b₁ ∧
    Bounded N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have honeImpl : ∀ N, Bounded N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded N₁ p → ArithmeticSubmoduleMatrixCondition (ev p) := fun p hp => ⟨p, 1, hp, honeImpl N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalMvPolynomial c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aevalEqEvalDerivation c' t ϑ B)
  have hLogEqBy_3 : Bounded N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_4 (boundedDegreeOptionEquivLeft_3 hB) g)
  have aevalEqEvalEval : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded g Q → ∃ b, Bounded N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * mvPolynomialInProof_13 c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := boundedDegreeEqEvalDerivation c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have filterInProof_54 : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hHrest
  have hDerivationIdentity_2 : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded g Q → ArithmeticSubmoduleMatrixCondition (mvPolynomialInProof_13 c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := aevalEqEvalEval Q hQ
    exact ⟨b, _, hb, hLogEqBy_3, filterInProof_54, hbe.symm⟩
  have hinv : ∀ y, ArithmeticSubmoduleMatrixCondition y → y ≠ 0 → ArithmeticSubmoduleMatrixCondition y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let intermediateFieldInProof_8 : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have elimInProof_170 : mvPolynomialInProof_13 c' x intermediateFieldInProof_8 = ∏ i, t i := by simp [intermediateFieldInProof_8, mvPolynomialInProof_13]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => mvPolynomialInProof_13 c' x (num f) / mvPolynomialInProof_13 c' x (den f)) ∪ Finset.univ.image
        fun f =>
        mvPolynomialInProof_13 c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), evalMvPolynomial c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ ArithmeticSubmoduleMatrixCondition y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (boundedDegreeOptionEquivLeft_3 (hA l)),
        JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (boundedDegreeOptionEquivLeft_3 hB), ?_, ?_⟩
      · exact (aevalEqEvalDerivation c' t ϑ B).trans_ne hHrest
      · exact (congrArg (· * x l) (aevalEqEvalDerivation c' t ϑ B)).trans
          ((hBA l).trans (aevalEqEvalDerivation c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hn0Impl, hd0Impl⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := aevalEqEvalEval _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := aevalEqEvalEval _ hd
      refine ⟨div_ne_zero hn0Impl hd0Impl, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero filterInProof_54 hd0Impl, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hDerivationIdentity_2 _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← elimInProof_170]
      exact hDerivationIdentity_2 intermediateFieldInProof_8 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by simp; omega)
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 Finset.univ _
              fun i _ => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _))
    · refine ⟨hNatAbs_2, ?_⟩
      have := hconst (X none + C k) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_6 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial none)
            (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by simpa using hk2Impl))))
      simpa [ev] using this
    · refine ⟨hk0Impl, ?_⟩
      have := hconst (C k) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (g := 1) (by simpa using hk2Impl)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (boundedDegreeOptionEquivLeft_3 (polynomialDerivative hW)))
      rwa [aevalEqEvalDerivation] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ ArithmeticSubmoduleMatrixCondition y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hMemUnionLeftIdentity_5 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have cardInProof_138 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWDvdN : NatDegreeBoundedDegreeCondition N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded N₂ D ∧ Bounded N₂ P ∧ mvPolynomialInProof_13 c' t D
          ≠ 0 ∧
          mvPolynomialInProof_13 c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, polynomialInProof_117⟩ := DegreeDerivativeLtTotalDegreeLeOfTheory.mvPolynomialDistinct_2 inverse c' t ϑ maximalIdealValuation_2 hWDvdN
        hEvalDerivationEqZero hminImpl h₁
        h₂ h0 hy
    exact ⟨D, P, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) hD, hP, hD0, polynomialInProof_117⟩
  choose D P hD hP hD0 polynomialInProof_117 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hValueNeZero_26 : mvPolynomialInProof_13 c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {mvPolynomialInProof_13 c' t dl, (mvPolynomialInProof_13 c' t dl)⁻¹}
  have hcasesInProof : ∀ y ∈ F, y ∈ F₀ ∨ y = mvPolynomialInProof_13 c' t dl ∨ y = (mvPolynomialInProof_13 c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hMemUnionLeftIdentity_2 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hcasesInProof y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hValueNeZero_26
    · exact inv_ne_zero hValueNeZero_26
  have hContinuousOnEqBy : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hcasesInProof y hy with h | rfl | rfl
    · exact hMemUnionLeftIdentity_2 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := mvPolynomialInProof_13 c' t dl) (b := (mvPolynomialInProof_13 c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hOneIdentity_13 : ∀ f : {y // y ∈ F}, ∃ p, Bounded N₃ p ∧ mvPolynomialInProof_13 c' t dl * f.1 = ev p := by
    intro f
    rcases hcasesInProof f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (hP _)
            (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename
                (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← polynomialInProof_117, aevalEqDerivation, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')
            (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aevalEqDerivation, h, map_mul]
    · refine ⟨1, honeImpl N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hValueNeZero_26, map_one]
  choose cInProof_6 cInProof_7 hOneIdentity_13 using hOneIdentity_13
  have subalgebraConditionGt_2 : ∀ y ∈ F₁, y ∈ F := fun y hy => hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_5 _ hy)
  have hCInProof_6 : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hContinuousOnEqBy _ (subalgebraConditionGt_2 _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨mvPolynomialInProof_13 c' x (num f) / mvPolynomialInProof_13 c' x (den f), subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let fderivIdentity_6 : Ψ → Φ := fun f => ⟨(mvPolynomialInProof_13 c' x (den f))⁻¹, hCInProof_6 (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let mulBoundInProof : Φ := ⟨ϑ + k, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, subalgebraConditionGt_2 _ (by simp [F₁])⟩
  let constantCoeffEqAdd : Φ := ⟨(mvPolynomialInProof_13 c' t dl)⁻¹, by simp [F]⟩
  let starIdentity_2 : Φ := ⟨(evalMvPolynomial c' t ϑ (Polynomial.derivative W))⁻¹, hCInProof_6 (by simp [F₁])⟩
  let 𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (cInProof_6 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hContinuousOnEqBy f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      primrecGtUnpair_2 := fun _ => pt
      monic := ⟨maximalIdealValuation_2, fun _ => Polynomial.monic_one⟩
      finrankBound_2 := fun _ => Nat.zero_le _
      finiteDimensionalLePow := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, mvPolynomialInProof_13 c' t 𝓜.dl * f.1 = evalMvPolynomial c' t ϑ (𝓜.el f) := fun f =>
    (hOneIdentity_13 f).trans (evalDerivationEqAeval_2 c' t ϑ (cInProof_6 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCondition_3 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c) c'' → IsUnit (mvPolynomialInProof_13 c'' T 𝓜.dl) →
          evalMvPolynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, mvPolynomialInProof_13 c'' T 𝓜.dl * v' f = evalMvPolynomial c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21 c' t ϑ
          Subtype.val) H = 0 →
        aeval (ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21 c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' maximalIdealValuation_2 hminImpl hEvalDerivationEqZero hgen
      (fun f hf => derivationEqZero c t hind c'' T hc hf) hu hΘ hvImpl H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let submoduleInProof_6 : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hcoord : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCondition_3 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c) c'' → IsUnit (mvPolynomialInProof_13 c'' T 𝓜.dl) →
          evalMvPolynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, mvPolynomialInProof_13 c'' T 𝓜.dl * v' f = evalMvPolynomial c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl i
    have h := spec S c'' T Θ v' hc hu hΘ hvImpl
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, co, t])
    simpa [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      AevalCondition_3 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c) c'' → IsUnit (mvPolynomialInProof_13 c'' T 𝓜.dl) →
          evalMvPolynomial c'' T Θ 𝓜.W = 0 →
      (∀ f, mvPolynomialInProof_13 c'' T 𝓜.dl * v' f = evalMvPolynomial c'' T Θ (𝓜.el f)) →
      v' starIdentity_2 * evalMvPolynomial c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl
    have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some starIdentity_2)) * submoduleInProof_6 - 1) (by
      rw [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, toRingHomEqEvalDerivation, aeval_X, sub_eq_zero] at h
  have theoremProved : AevalConditionIsUnitCondition_3 𝓜 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c) := by
    intro S _ c'' T Θ v' hc hu hΘ hvImpl
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hvImpl), fun f => ?_,
      hcoord S c'' T Θ v' hc hu hΘ hvImpl, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, pt])
      simpa [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, sub_eq_zero] using h
  have complete : AevalConditionIsUnitCondition_4 𝓜 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c) := by
    refine ⟨mulBoundInProof, sa', constantCoeffEqAdd, starIdentity_2, fun S _ c'' T Θ v' hc hu hΘ hvImpl =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hvImpl⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl
          (X (Sum.inr (some mulBoundInProof)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, mulBoundInProof, sa'])
      simpa [ExplicitBounds.MvPolynomialPolynomialRootClsData.elimInProof_21, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some constantCoeffEqAdd)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, derivationIdentity_30, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
      rwa [map_sub, map_mul, map_one, derivationIdentity_30, aeval_X, sub_eq_zero] at h
  have hPowEqMatrix := powBoundInProof_50 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hPowEqMatrix b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hPowEqMatrix g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have ltTransPolynomialIdentityLt : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hlinImpl : 6 * g + 11 ≤ G^[4] g :=
    le_trans (addLePow_17 g) ((hPowEqMatrix g).trans (h12.trans (h23.trans ltTransPolynomialIdentityLt)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := addLePow_24 _
    exact e1.trans (e2.trans ((hPowEqMatrix _).trans ltTransPolynomialIdentityLt))
  have bounded : EffectiveFormSteps.CardArithmeticCondition (G^[4] g) 𝓜 := by
    refine ⟨?_, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ((?_ : _ ≤ N₃).trans hN₃)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_3 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (hW.2 j)⟩,
      fun f => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree hN₃ (cInProof_7 f)), fun _ =>
              JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨theoremProved, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hValueNeZero_26, hEvalDerivationEqZero, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hvImpl⟩
  refine ⟨funext (hcoord S c'' T Θ v' hc hu hΘ hvImpl), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hvImpl (X (Sum.inr (some (fderivIdentity_6 f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aevalEqDerivation_3, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hvImpl
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aevalEqDerivation_3, aevalEqDerivation_3, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hvImpl (rename ρ h)
        (by rw [aevalEqDerivation_3]; exact hh)
    rwa [aevalEqDerivation_3] at h'

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
