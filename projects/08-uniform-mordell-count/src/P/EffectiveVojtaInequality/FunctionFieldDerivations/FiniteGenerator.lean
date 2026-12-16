module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial
open Arithmetic.WittVectorMethod.Core (ModelInProof)

theorem eInclusion_3 {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem mulIdentity_368 {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have hL1Impl : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have hMulEqMulInvCancel_2 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * hMulEqMulInvCancel_2 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * hL1Impl - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem finiteGenerator : ArithmeticCondition_22 := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, oneLeExpExp, hT, hη, hrk, hstepImpl, homogeneousInProof_3⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, maximalIdealValuation_2, hW, hW', hminImpl, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      matrixDet_2 X.D (η (par β)) * η (par β) (pos β) * n = -(matrixDet_2 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (hstepImpl β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du algebraMapInProof_173 hZeroLtOneDistinct_2 hcasesInProof_2 hP using hex
  obtain ⟨a₀, subringInProof_504, ha₀, ha₀', hsub⟩ : ∃ a₀ subringInProof_504 : X.K, a₀ ≠ 0 ∧ subringInProof_504 ≠ 0 ∧ a₀ - subringInProof_504 = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, hEInclusion_2, hEInclusion⟩ := eInclusion_3
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => matrixDet_2 X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image algebraMapInProof_173 ∪ {evalDerivation c X.T ϑ (Polynomial.derivative W), a₀, subringInProof_504}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact hZeroLtOneDistinct_2 β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact hcasesInProof_2 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have hInlIdentity_27 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have hMemUnionLeftIdentity_8 : ∀ β, (matrixDet_2 X.D (η β))⁻¹ ∈ F₀ := fun β => hEInclusion _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have hMemUnionLeftIdentity_6 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => hEInclusion _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have hMemUnionLeftIdentity_7 : ∀ β, (algebraMapInProof_173 β)⁻¹ ∈ F₀ := fun β => hEInclusion _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have hPolynomialIdentity_16 : (evalDerivation c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    hEInclusion _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have hHcases_2 : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hMemUnionRightIdentity_2 : subringInProof_504 ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have hPolynomialEqDerivation : ∀ p r, evalDerivation c X.T ϑ (p * Polynomial.C r) = evalDerivation c X.T ϑ p * derivationInProof_2 c X.T r := fun p r => by
    simp only [evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, hValueNeZero_26, hHcases⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, derivationInProof_2 c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, derivationInProof_2 c X.T dl * f.1 = evalDerivation c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), hPolynomialEqDerivation, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {derivationInProof_2 c X.T dl, (derivationInProof_2 c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = derivationInProof_2 c X.T dl ∨ y = (derivationInProof_2 c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, hMemUnionLeftIdentity_2, hHcases_4, hcasesInProof, hF0, hContinuousOnEqBy⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (derivationInProof_2 c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = derivationInProof_2 c X.T dl ∨ y = (derivationInProof_2 c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {derivationInProof_2 c X.T dl, (derivationInProof_2 c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact hEInclusion_2 y h
      · exact hValueNeZero_26
      · exact inv_ne_zero hValueNeZero_26
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (hEInclusion y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hOneIdentity_13 : ∀ f : {y // y ∈ F}, ∃ p, derivationInProof_2 c X.T dl * f.1 = evalDerivation c X.T ϑ p := by
    intro f
    rcases hcasesInProof f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := hHcases ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (derivationInProof_2 c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ hValueNeZero_26]
      simp only [evalDerivation, Polynomial.eval₂_one]
  choose el hOneIdentity_13 using hOneIdentity_13
  let 𝓜 : ModelInProof γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, hContinuousOnEqBy f.1 f.2⟩
      fr := fun β i => ⟨η β i, hMemUnionLeftIdentity_2 _ (hInlIdentity_27 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_6 β)⟩
      u' := fun β => ⟨(algebraMapInProof_173 β)⁻¹, hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_7 β)⟩
      primrecGtUnpair_2 := fun β => ⟨(matrixDet_2 X.D (η β))⁻¹, hMemUnionLeftIdentity_2 _ (hMemUnionLeftIdentity_8 β)⟩
      monic := ⟨maximalIdealValuation_2, fun _ => Polynomial.monic_X⟩
      finrankBound_2 := fun β => (hη β).2.2
      finiteDimensionalLePow := hrk
      step := fun β h => ⟨(hstepImpl β h).1, fun i hi => Subtype.ext ((hstepImpl β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, hMemUnionLeftIdentity_2 _ hPolynomialIdentity_16⟩
  have hidImpl : EvalDerivationPolynomialCondition 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun oneLeExpExp i, ?_, ?_⟩
    · show (matrixDet_2 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [oneLeExpExp]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, mulIdentity_368 (hη β).1 (hη (par β)).1 (hZeroLtOneDistinct_2 β) (hcasesInProof_2 β) h3⟩
      · show (du β)⁻¹ * derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (hZeroLtOneDistinct_2 β)
      · show (algebraMapInProof_173 β)⁻¹ * derivationInProof_2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (hcasesInProof_2 β)
  have hPowBound_83 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      AevalCondition_2 (evalEqZero_4 c) c' → IsUnit (derivationInProof_2 c' T' 𝓜.dl) → evalDerivation c' T' Θ 𝓜.W = 0 →
      (∀ f, derivationInProof_2 c' T' 𝓜.dl * v' f = evalDerivation c' T' Θ (𝓜.el f)) →
      AevalCondition_2 (evalEqZero_4 (elimInProof_21 c X.T ϑ Subtype.val)) (elimInProof_21 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' maximalIdealValuation_2 hminImpl hW hOneIdentity_13 (free X.K X.κ γ (Fin X.s) c X.T hPowBound_83 X.basis.1 S c' T' hc') hunit hΘ hv'
  let mulBoundInProof : {y // y ∈ F} := ⟨a₀, hMemUnionLeftIdentity_2 _ hHcases_2⟩
  let sa' : {y // y ∈ F} := ⟨subringInProof_504, hMemUnionLeftIdentity_2 _ hMemUnionRightIdentity_2⟩
  let constantCoeffEqAdd : {y // y ∈ F} := ⟨(derivationInProof_2 c X.T dl)⁻¹, hHcases_4⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, hValueNeZero_26, hW, hOneIdentity_13, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') hidImpl
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨mulBoundInProof, sa', constantCoeffEqAdd, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hsatImpl := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hsatImpl (MvPolynomial.X (Sum.inr (some mulBoundInProof)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [evalEqZero_4, RingHom.mem_ker, map_sub, aeval_X, elimInProof_21, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := hsatImpl (MvPolynomial.X (Sum.inr (some constantCoeffEqAdd)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [evalEqZero_4, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, elimInProof_21,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← derivationEqAeval]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hValueNeZero_26))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, elimInProof_21, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← derivationEqAeval] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hsatImpl hidImpl).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := homogeneousInProof_3 β
    exact ⟨β', π, h⟩

end Arithmetic.V.MvPolynomialPolynomialRootClsData

