import P.AbcPolynomialMethod.EffectiveAlgebraBounds.MvPolynomial3
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.IsHomogeneousGenCondition_2
open Arithmetic NumberFieldAbc.GrowthSteps

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem powBoundInProof_295 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (powBoundInProof_295 hG b)

theorem matrixEqFinitePlace {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (powBoundInProof_295 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (addBound_9 hG _))

theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem addBound_138 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hvImpl : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra.IsHomogeneousGenCondition_2

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial Arithmetic.V.EffectiveForm NumberFieldAbc.UniformEffectiveAlgebra NumberFieldAbc.UniformEffectiveAlgebra.IsHomogeneousGenCondition_2
  NumberFieldAbc.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory _root_.AbcStatement
open Fintype (card)

theorem hstepHquot (relation : UniformEffectiveAlgebra.MonotoneConditionCondition_3) (derivative : UniformEffectiveAlgebra.CharZeroMvPolynomialCondition_10)
    (factor : UniformEffectiveAlgebra.NumberFieldPolynomialCondition_3) :
    ArithmeticCondition_10 := by
  intro a G G' hstepImpl hquot hetale hRangeFilter g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hstepImpl.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hValueNonneg_35 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hvImpl => (hB i).symm ▸ UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.matrixEqFinitePlace hG hu hvImpl
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.monotoneGtPow hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.valueNonneg_2 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hetale g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hCombEqSubMem, hxl⟩ :=
      derivative s F K ι (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) x (x ∘ e) hP0 hind hPx
  have hNatDegreeIdentity : (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.polynomialLeNatDegree _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hNatDegreeIdentity_7 : V.totalDegree ≤ G^[2] g := (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.totalDegreeBound_5 hP0
      hVW).trans hNatDegreeIdentity
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hLogIdentity_70 : ∀ α, ht ((JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialIdentity_64,
        UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialEqAeval_9]
    exact hquot _ F γ c _ ⟨_, 1, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeSumAlgEquiv
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename hPb Sum.swap) α,
        UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegreeMvPolynomial_2 _, by simp,
      by simp⟩
  have hHPdegIdentity := hRangeFilter (G^[2] g) F (ι ⊕ Option (Fin s)) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) V _ hcard
      hP0 hNatDegreeIdentity hLogIdentity_70 hVW hV1
  set germInProof_16 : K := ∑ l, (μ l : K) * x l with hLeTransIdentity_21
  have hAevalIdentity_77 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim germInProof_16 (x ∘ e)) (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_228 μ R) =
          aeval (UniformEffectiveAlgebra.elimInProof_17 μ x (x ∘ e)) R := by
    intro R
    rw [UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_228, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [UniformEffectiveAlgebra.elimInProof_17, hLeTransIdentity_21]
  set V₁ := UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_228 μ V with hV₁
  have hAevalIdentity_73 : aeval (fun o : Option (Fin s) => o.elim germInProof_16 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, hAevalIdentity_77]; exact hVx
  have hHmono : V₁ ≠ 0 := by
    intro h0
    apply hCombEqSubMem
    rw [← hAevalIdentity_77, ← UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.pderivEqMvPolynomial_2, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hFactor_3, hFactor_2, hFactor_4, hd0Impl, hminImpl⟩ := factor s F K V₁ germInProof_16 (x ∘ e) hHmono hind hAevalIdentity_73
  have hTotalDegreeIdentity_4 : V₁.totalDegree ≤ G^[2] g := (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialLeTotalDegree_3 μ
      V).trans hNatDegreeIdentity_7
  have hTotalDegreeIdentity_3 : V₂.totalDegree ≤ G^[2] g := (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.totalDegreeBound_5 hHmono
      hFactor_3).trans hTotalDegreeIdentity_4
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.addBound_9 hG _)
  have eqnsInProof_3 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    · refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 ?_
      simpa using (hμ l).trans (hNatDegreeIdentity.trans Nat.lt_two_pow_self.le)
    · exact JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
  have hMvPolynomialBoundedDegree : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded m R →
      Bounded (m + m * G^[2] g) (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_198 μ R) :=
          fun hR => JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.aevalLeSupportCoeff hR _ eqnsInProof_3
  have hCoeffLeTotalDegree : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hSupportIdentity_7 : V₁ = UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211
        (fun α : V.support => V.coeff α)
            (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_198 μ (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.specIdentity V id)) := by
      rw [UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialIdentity_60,
          UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialEqQ V id _ (fun _ => rfl)]
    rw [hSupportIdentity_7, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialEqAeval_9]
    exact hquot _ F V.support _ _ ⟨_, 1, JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeSumAlgEquiv
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hMvPolynomialBoundedDegree
          (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.specIdentityBound V id)) Sum.swap) β,
              UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
  have hcardImpl : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at hd0Impl hminImpl
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0Impl.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨hMvPolynomialSupport_2, hVh, hMvPolynomialSupport⟩ : ∃ hMvPolynomialSupport_2 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c' hMvPolynomialSupport_2 = V ∧
          Bounded (V.totalDegree + 1 + V.support.card) hMvPolynomialSupport_2 :=
    ⟨UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.specIdentity V
        fun α => Sum.inr (Sum.inl α), UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialEqQ _ _ _
            fun _ => rfl,
        UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.specIdentityBound _ _⟩
  obtain ⟨W₂, hPolynomialMvPolynomial_10, hPolynomialMvPolynomial_11⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ NatDegreeBoundedDegreeCondition (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentity_20 (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.specIdentity V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentityEqOptionEquivLeft, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialEqQ
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentity_99 (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.specIdentityBound _
          _)⟩
  have hℓ : UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hPolynomialMvPolynomial_10, Polynomial.coeff_map]; rfl
  have hValueNonneg_25 : UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨mvPolynomialInProof_1023, hBmap, hBBound_6⟩ : ∃ mvPolynomialInProof_1023 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), mvPolynomialInProof_1023.map
          (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom =
        optionEquivLeft F (Fin s) (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_228 μ (pderiv (Sum.inr none) V)) ∧
          NatDegreeBoundedDegreeCondition (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) mvPolynomialInProof_1023 :=
    ⟨UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentity_20 (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_198 μ (pderiv (Sum.inr
        (Sum.inr none)) hMvPolynomialSupport_2)),
      by rw [UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentityEqOptionEquivLeft, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialIdentity_60,
           ← UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.pderivEqMvPolynomial, hVh],
      UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentity_99 (hMvPolynomialBoundedDegree
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 hMvPolynomialSupport _))⟩
  have hA : ∀ l, ∃ localizationAwayInProof_14 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      localizationAwayInProof_14.map (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom =
        optionEquivLeft F (Fin s) (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_228 μ (-pderiv (Sum.inl l) V)) ∧
          NatDegreeBoundedDegreeCondition (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) localizationAwayInProof_14 := fun l =>
    ⟨UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentity_20 (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_198 μ (-pderiv (Sum.inr
        (Sum.inl l)) hMvPolynomialSupport_2)),
      by rw [UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentityEqOptionEquivLeft, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialIdentity_60,
           map_neg, ← UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.pderivEqMvPolynomial, hVh],
      UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.aevalIdentity_99 (hMvPolynomialBoundedDegree
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_5
              (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 hMvPolynomialSupport _)))⟩
  choose localizationAwayInProof_14 hMapRingHom hAb using hA
  have he := UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.algebraMapEqAeval_4 c' (x ∘ e)
  have oneLeExpExp : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [evalMvPolynomial, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [oneLeExpExp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hIdealInclusionEqDifPos : mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hValueNonneg_25 (hind (h.trans (map_zero _).symm))
  have evalEqNatDegree : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom).natDegree ≤ D →
        evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e)
            (mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germInProof_16)
          (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1)) D q) =
        mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalMvPolynomial
            (algebraMap F K ∘ c')
            (x ∘ e) germInProof_16 q := by
    intro q D hD
    rw [evalMvPolynomial, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIffEqRange, hsum q germInProof_16 D hD]
  have hOneBound_30 : evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e) germInProof_16 mvPolynomialInProof_1023 =
      aeval (UniformEffectiveAlgebra.elimInProof_17 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [oneLeExpExp, hBmap, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.optionEquivLeftEqAeval_4, hAevalIdentity_77]
  have hAv : ∀ l, evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e) germInProof_16 (localizationAwayInProof_14 l) =
      -aeval (UniformEffectiveAlgebra.elimInProof_17 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [oneLeExpExp, hMapRingHom, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.optionEquivLeftEqAeval_4, hAevalIdentity_77, map_neg]
  have hAlgebraMapIdentity_96 : evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e) germInProof_16 W₂ = 0 := by
    rw [oneLeExpExp, hPolynomialMvPolynomial_10, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.optionEquivLeftEqAeval_4]
    exact hFactor_4
  have finiteIndexInProof_27 : (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIffLeD _ d W₂))
  have hDegreeEqMinpoly : (Polynomial.X ^ (d + 1) + UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have hAlgebraMapCoeff : evalMvPolynomial (algebraMap F K ∘ c') (x ∘ e)
      (mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germInProof_16)
      (Polynomial.X ^ (d + 1) + UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ germInProof_16 (d + 1) (by rw [hPolynomialMvPolynomial_10, hQ₂])
    rw [hAlgebraMapIdentity_96, Finset.sum_range_succ] at h1
    rw [evalMvPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIffEqRange]
    linear_combination (mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : mvPolynomialInProof_13 (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          mvPolynomialInProof_13 (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germInProof_16 := by
    rw [map_mul, map_sum, hLeTransIdentity_21]
    congr 1
    · simp [mvPolynomialInProof_13, eval₂_rename, Sum.elim_comp_map]
    · simp [mvPolynomialInProof_13]
  have hBD : (mvPolynomialInProof_1023.map (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hBBound_6.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((localizationAwayInProof_14 l).map (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.mvPolynomialInProof_211 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hAb l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hvImpl => hij ▸ (hB _).symm ▸ UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.matrixEqFinitePlace hG hu hvImpl
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (hstepImpl.2 g)
  have hValuationEqOne_4 : V.support.card ≤ G^[3] g := by
    refine (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.supportLeTotalDegree_2 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.powBoundInProof_295 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSupportEqBy_12 : V₂.support.card ≤ G^[3] g := by
    refine (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.supportLeTotalDegree_2 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.powBoundInProof_295 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have zModCastHom_3 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hNatDegreeIdentity_7.trans h23) hValuationEqOne_4
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hTotalDegreeIdentity_3.trans h23) hSupportEqBy_12
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with totalDegreeSupport
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with totalDegreeSupport_2
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have h6Impl := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with denInProof_12
  have hAddIdentity_90 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hBoundedDegreeIdentity_5 : Bounded D (W₂.coeff (d + 1)) := JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
      (by omega) (hPolynomialMvPolynomial_11.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1)) d W₂,
    UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) mvPolynomialInProof_1023,
    fun l => UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (localizationAwayInProof_14 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add finiteIndexInProof_27, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hAlgebraMapCoeff, UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.algebraMapDerivation c' (x ∘ e) germInProof_16 _ (d + 1) _ hDegreeEqMinpoly hValueNonneg_25 hminImpl,
        ?_, fun l => ?_⟩
    · rw [evalEqNatDegree mvPolynomialInProof_1023 _ hBD, hOneBound_30]
      exact mul_ne_zero (pow_ne_zero _ hIdealInclusionEqDifPos) hCombEqSubMem
    · rw [evalEqNatDegree mvPolynomialInProof_1023 _ hBD, evalEqNatDegree (localizationAwayInProof_14 l) _ (hAD l), hOneBound_30, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hValuationEqOne_4 hSupportEqBy_12
    have hPowBound_78 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hPowBound_78) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hHPdegIdentity α).trans ((UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.addBound_138 (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have hSupportEqBy_5 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have hCoeffEqBy_8 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (hCoeffLeTotalDegree β).trans ((UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.addBound_138 hX hSupportEqBy_5).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ zModCastHom_3
        omega
      have hvImpl : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hValuationEqOne_4.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hvImpl
    have hCoeffEqBy_6 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hRangeFilter (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hcardImpl hHmono hTotalDegreeIdentity_4 hCoeffEqBy_8 hFactor_3 hFactor_2
          β).trans
        ((UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.addBound_138 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have hPowIdentity_25 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hstepImpl.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.valueNonneg_2 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.addBound_9 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ hPowIdentity_25
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans hPowIdentity_25)
    · exact (hCoeffEqBy_6 β).trans hPowIdentity_25
  · have htermImpl : ∀ l ∈ (Finset.univ : Finset ι), Bounded (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3 (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4
          (by simpa using (hμ l).trans (hNatDegreeIdentity.trans Nat.lt_two_pow_self.le)))
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    refine JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree ?_ (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree_3
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hPolynomialMvPolynomial_11.2 (d + 1)) (Sum.map id e))
      (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 Finset.univ _ htermImpl))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((UniformEffectiveAlgebra.IsHomogeneousGenCondition_2.powBoundInProof_50 hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) zModCastHom_3 ha4
    have h6Impl := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) h6Impl) (by norm_num)
  · have hdd : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hTotalDegreeIdentity_3
    refine UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegree_7
        (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.polynomialInProof_20
      (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff_15 (D := d) hPolynomialMvPolynomial_11 (hPolynomialMvPolynomial_11.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegree_7
      (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff_15
          (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegree_7 hBBound_6 (by omega)) hBoundedDegreeIdentity_5) hAddIdentity_90
  · exact fun l => UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegree_7
        (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.evalIff_15
        (UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory.boundedDegree_7 (hAb l) (by omega)) hBoundedDegreeIdentity_5) hAddIdentity_90

end ExplicitBounds.NumberFieldAbc.GrowthSteps
