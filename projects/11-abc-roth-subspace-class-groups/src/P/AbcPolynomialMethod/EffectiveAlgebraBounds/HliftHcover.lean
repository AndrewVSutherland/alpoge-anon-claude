import P.AbcPolynomialMethod.EffectiveAlgebraBounds.Index
import P.AbcPolynomialMethod.EffectiveAlgebraBounds.SupportCoeff

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial NumberField _root_.AbcStatement Arithmetic.V.EffectiveForm
  NumberFieldAbc.UniformEffectiveAlgebra NumberFieldAbc.UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory
open Fintype (card)

theorem hliftHcover (specIdentity : UniformEffectiveAlgebra.NumberFieldMvPolynomialCondition_25) (relation : UniformEffectiveAlgebra.NumberFieldMvPolynomialCondition_13)
    (model : UniformEffectiveAlgebra.MonotoneConditionCondition_2) :
    ArithmeticCondition_21 := by
  intro hlift transcendentalAlgebraMap_9 hcover a G G' hstepImpl hquot hetale hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι hliftHcover_2 hρ
    het hx0 hnd
  obtain ⟨hcastInProof, h9Impl⟩ := hstepImpl
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hEmptyGtFinrank, hind⟩ := specIdentity hlift F γ ι s c e ρ x het
  have hRelation := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.pderivMapMvPolynomialGt _ c ρ x' hEmptyGtFinrank
  obtain ⟨γ', _, c', j, θ, W, B, A, hAddBound_21, hθ, hW, hB, hA, hmonImpl, hrestImpl⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hRelation hind
  dsimp only at hrestImpl
  obtain ⟨hEvalDerivationEqZero, hminImpl, hHrest, hBA⟩ := hrestImpl
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hRelation_2 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, mvPolynomialInProof_13 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (mvPolynomialInProof_13 (algebraMap F K ∘ c) x' P) = mvPolynomialInProof_13 c x P := by
    intro P
    have h := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.derivationIdentity_31 z hF c x' hxA P
    rwa [hvx] at h
  have hAevalIdentity_4 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      mvPolynomialInProof_13 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          mvPolynomialInProof_13 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.derivationIdentity_22, Function.comp_assoc, hAddBound_21.1]
  have hNeInProof : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, mvPolynomialInProof_13 c x P ≠ 0 →
      mvPolynomialInProof_13 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hAevalIdentity_4] at h0
    apply hP
    rw [← (hspec P).2, h0, UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.valueEqZero_2]
  have hMulNeZeroDistinct : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.valueEqZero_2])
  set g₁ := G g + a + g with hg₁
  have hFInProof := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.addBound_9 hcastInProof g
  have hHmonoIdentity : g₁ ≤ G^[2] g := by
    have h := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_279 hcastInProof (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hAddBound_21.2.1
    omega
  obtain ⟨Φ, _, 𝓜, matrixVandermondeEq, co, sym, hSymHuniv_2, -, hptImpl, hSymHuniv, huniv⟩ :=
      model transcendentalAlgebraMap_9 hcover a G hcastInProof hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
        (by omega) hθ) (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.boundedDegree_7 (by omega) hW)
            (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.boundedDegree_7 (by omega) hB)
    (fun l => UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.boundedDegree_7 (by omega) (hA l)) hmonImpl hind hMulNeZeroDistinct
    (fun f => ⟨JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree (by omega)
        (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hnd f).1 _),
      JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree
          (by omega) (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hnd f).2.1 _),
              hNeInProof _ (hnd f).2.2.1,
          hNeInProof _ (hnd f).2.2.2⟩)
    hEvalDerivationEqZero hminImpl hHrest hBA
  set N := G^[4] g₁ with hN
  have hPowEqLeTrans_9 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_6 hcastInProof le_rfl hHmonoIdentity
  have hitImpl : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_6 hcastInProof hi le_rfl).trans (h9Impl g)
  have encodeInProof_9 : G g ≤ N := by
    have h := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_6 hcastInProof (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have coefficientNormInProof_5 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hitImpl 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.valueNonneg_54 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hAddBound_21.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAddBound_21.2.1) (by positivity)
  by_cases hDl : mvPolynomialInProof_13 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hptImpl.1.ne_zero
      rw [← UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.aevalIdentity_15, h0, map_zero]
    have hvan : aeval (x ∘ e) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c' 𝓜.dl) = 0 := by
      rw [UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.aevalEqDerivation_4]
      exact hDl
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hSymHuniv_2.2.2.2.1 hsub hvan
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.addBound_178 hcastInProof (by omega) (encodeInProof_9.trans hPowEqLeTrans_9)).trans coefficientNormInProof_5
    refine UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.arithmeticOne hrel (hPowEqLeTrans_9.trans (hitImpl 6 (by omega))) ?_
    have := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.addBound_102 (Y := 0) hS le_rfl hC hM
    simpa using this
  have hPowEqHmono : G g ≤ G' g := by
    have h := hitImpl 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hBoundedDegreeIdentity_9 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded g h ∧ mvPolynomialInProof_13 c x h = 0 ∧
      mvPolynomialInProof_13 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, listHeightLog, hh'⟩ := hBoundedDegreeIdentity_9
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hMvPolynomialIdentity_21⟩ := hetale g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh hRelation
    rw [UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.aevalIdentity_15 c x' h] at hMvPolynomialIdentity_21
    have hrel := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.filterUniv relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, listHeightLog]) hMvPolynomialIdentity_21
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.addBound_9 hcastInProof (G g); omega)
      (hitImpl 2 (by omega))
    refine UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.arithmeticOne hrel hPowEqHmono (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at hBoundedDegreeIdentity_9
    obtain ⟨hDmem, hAevalIdentity_31⟩ := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.derivationIdentity_31 z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [hRelation_2] at hAevalIdentity_31
    obtain ⟨hRingKrullDim, hDerivationIdentity_21⟩ := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.derivationIdentity_31 z hF c' x' hxA θ
    rw [hvx] at hDerivationIdentity_21
    have hValuationIdentity_4 : ∀ f, matrixVandermondeEq f ∈ z.A ∧
        mvPolynomialInProof_13 c' (x ∘ e) 𝓜.dl * z.val (matrixVandermondeEq f) = evalMvPolynomial c' (x ∘ e)
            (mvPolynomialInProof_13 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hEmem, hEval⟩ := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.algebraMapIdentity_111 z hF c' (x' ∘ e)
          (fun i => hxA _) hRingKrullDim (𝓜.el f)
      rw [hRelation_2, hDerivationIdentity_21] at hEval
      have hinv : (mvPolynomialInProof_13 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hDmem (by rw [hAevalIdentity_31]; exact hDl)
      have hmem : matrixVandermondeEq f ∈ z.A := by
        have h := hptImpl.2.2 f
        have hq : matrixVandermondeEq f = (mvPolynomialInProof_13 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalMvPolynomial (algebraMap F K ∘ c') (x' ∘ e) (mvPolynomialInProof_13 (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hptImpl.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hEmem
      refine ⟨hmem, ?_⟩
      rw [← hAevalIdentity_31, ← UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.algebraMapInProof_2 z hDmem hmem, hptImpl.2.2 f, hEval]
    have hWx : evalMvPolynomial c' (x ∘ e) (mvPolynomialInProof_13 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hOrder⟩ := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.algebraMapIdentity_111 z hF c' (x' ∘ e)
          (fun i => hxA _) hRingKrullDim 𝓜.W
      rw [hRelation_2, hDerivationIdentity_21, hptImpl.2.1, UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.valueEqZero_2] at hOrder
      exact hOrder.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, mvPolynomialInProof_13 c' x θ,
        fun f => z.val (matrixVandermondeEq f),
      co, sym, ⟨hAddBound_21.1, hAddBound_21.2.1.trans hPowEqHmono, fun k => (hAddBound_21.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqHmono) (by positivity))⟩,
      UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.isAdmissibleInProof_4 (hPowEqLeTrans_9.trans (hitImpl 6 (by omega))) hSymHuniv_2,
          ⟨isUnit_iff_ne_zero.mpr hDl, hWx, fun f => (hValuationIdentity_4 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show matrixVandermondeEq (co l) = x' l from congrFun hSymHuniv l, (hx l).2]
    · intro f
      have hq := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.quotOfSizeElim c' x e θ (𝓜.el f) 𝓜.dl
          (JacobianCriterionHeights.BallEtaleSizedIteratesData.MvPolynomialBoundedDegreeCondition.boundedDegree encodeInProof_9 hθ)
          (hSymHuniv_2.2.2.2.2.2.1 f)
        hSymHuniv_2.2.2.2.1 hDl (hValuationIdentity_4 f).2
      have hFinrankIdentity := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hFinrankIdentity
      simp only [Sum.elim_inl, Sum.elim_inr] at hFinrankIdentity
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_279 hcastInProof N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_6 hcastInProof (i := 2) (j := 2) le_rfl hPowEqLeTrans_9
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hcastInProof.1 hsq) h
      have hMap_15 : G g ≤ G^[8] g := by
        have h := UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.powBoundInProof_6 hcastInProof (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have frameInProof_17 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h9Impl g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.addBound_178 hcastInProof (by omega) hMap_15).trans frameInProof_17
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.valueNonneg_54 _
      rw [← add_assoc] at hFinrankIdentity
      exact hFinrankIdentity.trans (UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.addBound_102 hS hX hC hM)
    · intro S _ c'' T Θ v' hsatImpl hpt'
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hsatImpl hpt'
      refine ⟨h1, fun f => ?_, fun h hh listHeightLog => ?_⟩
      · simpa only [UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.derivationIdentity_22] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hAevalIdentity_4]; exact hBoundedDegreeIdentity_9 h hh listHeightLog)
        rwa [UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory.derivationIdentity_22] at h4

end ExplicitBounds.NumberFieldAbc.GrowthSteps
