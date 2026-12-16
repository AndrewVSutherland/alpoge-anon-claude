import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldAlgebraicNumbersCondition
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof3
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.IsogenyEstimates.Conj

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.IsSeparableTowerBotOfIsSeparableTheory

open IsogenyEstimates IsogenyEstimates.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "subfieldInProof" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem isAlgebraicSubfield : @Algebra.IsAlgebraic ℚ subfieldInProof _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K subfieldInProof
  convert h

theorem isAlgClosureSubfield : @IsAlgClosure ℚ subfieldInProof _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, isAlgebraicSubfield⟩

theorem normalIntermediateField_2 (X : IntermediateField ℚ subfieldInProof) :
    Normal ℚ (IntermediateField.normalClosure ℚ X subfieldInProof) := by
  have := isAlgClosureSubfield (K := K)
  have hN : @Normal ℚ subfieldInProof _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X subfieldInProof

theorem isGaloisIntermediateField_3 (X : IntermediateField ℚ subfieldInProof) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X subfieldInProof) := by
  have := isAlgClosureSubfield (K := K)
  have hS : @Algebra.IsSeparable ℚ subfieldInProof _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X subfieldInProof) subfieldInProof
  have := normalIntermediateField_2 X
  exact IsGalois.mk

theorem finiteDimensionalIntermediateField_12 (S S' : Set subfieldInProof) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K subfieldInProof) ∪ S ∪ S')) := by
  have := isAlgebraicSubfield (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h1Impl : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K subfieldInProof))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K subfieldInProof)) =
        (algebraMap K subfieldInProof).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem evalNeZero_2 (fr : Frame W) (T : Pt W) {x : subfieldInProof}
    (hx : x ∈ Set.range (algebraMap K subfieldInProof) ∪ Set.range fr.e ∪ {fr.s, fr.frameInProof_44.s, fr.frameInProof_45.s,
      pointSubmodule (fr.mvPolynomialEqAeval T), pointSubmodule_2 (fr.mvPolynomialEqAeval T), pointSubmodule (fr.frameInProof_44.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_44.mvPolynomialEqAeval T), pointSubmodule (fr.frameInProof_45.mvPolynomialEqAeval T),
      pointSubmodule_2 (fr.frameInProof_45.mvPolynomialEqAeval T)}) : x ∈ KInProof fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem fderivIdentity_16 (fr : Frame W) (T : Pt W) : FiniteDimensional ℚ (KInProof fr T) := by
  have := finiteDimensionalIntermediateField_12 (Set.range fr.e) ({fr.s, fr.frameInProof_44.s, fr.frameInProof_45.s, pointSubmodule (fr.mvPolynomialEqAeval T), pointSubmodule_2 (fr.mvPolynomialEqAeval T),
    pointSubmodule (fr.frameInProof_44.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_44.mvPolynomialEqAeval T), pointSubmodule (fr.frameInProof_45.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_45.mvPolynomialEqAeval T)} : Set subfieldInProof)
    (Set.finite_range _) (Set.toFinite _)
  unfold KInProof
  infer_instance

theorem numberFieldInProof_4 (fr : Frame W) (T : Pt W) : NumberField (KInProof fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (KInProof fr T)).injective
    to_finiteDimensional := fderivIdentity_16 fr T }

theorem isGaloisInProof_3 (fr : Frame W) (T : Pt W) : IsGalois ℚ (KInProof fr T) := by
  unfold KInProof
  exact isGaloisIntermediateField_3 _

theorem aMemAlgebraicClosure (fr : Frame W) (y : subfieldInProof)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet subfieldInProof) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have realInProof_35 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hVAddEqB : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, gLePow, v6⟩ := IsogenyEstimates.C.AddYEquationTheory.powIdentity_342 fr
  rw [hb2, realInProof_35, hVAddEqB, v2, gLePow, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with h6Impl | h6Impl
  · exact ⟨1, sub_eq_zero.1 h6Impl⟩
  · exact ⟨2, sub_eq_zero.1 h6Impl⟩

theorem xMembership_39 (fr : Frame W) (T : Pt W) (x : subfieldInProof) (hx : x ∈ intermediateFieldAlgebraicClosure W) : x ∈ KInProof fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K subfieldInProof) ∪ Set.range fr.e ∪
    {fr.s, fr.frameInProof_44.s, fr.frameInProof_45.s, pointSubmodule (fr.mvPolynomialEqAeval T), pointSubmodule_2 (fr.mvPolynomialEqAeval T), pointSubmodule (fr.frameInProof_44.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_44.mvPolynomialEqAeval T),
      pointSubmodule (fr.frameInProof_45.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_45.mvPolynomialEqAeval T)})
  let X' : IntermediateField K subfieldInProof := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : intermediateFieldAlgebraicClosure W ≤ X' := by
    unfold intermediateFieldAlgebraicClosure
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := aMemAlgebraicClosure fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem toAffineEqAddOrderOf [W.IsElliptic] (E : IntermediateField ℚ subfieldInProof) (fr' : Frame W) (T : Pt W)
    (hl : fr'.lam ∈ E) (hx : pointSubmodule (fr'.mvPolynomialEqAeval T) ∈ E) (hy : pointSubmodule_2 (fr'.mvPolynomialEqAeval T) ∈ E) :
    ∃ leRflLtPowSelf : (weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf leRflLtPowSelf = addOrderOf T ∧
      ((pointSubmodule leRflLtPowSelf : E) : subfieldInProof) = pointSubmodule (fr'.mvPolynomialEqAeval T) ∧ ((pointSubmodule_2 leRflLtPowSelf : E) : subfieldInProof) = pointSubmodule_2 (fr'.mvPolynomialEqAeval T) := by
  classical
  obtain ⟨_, haddImpl, hbij⟩ := IsogenyEstimates.C.addIdentityBijective K W fr'
  have hordImpl : addOrderOf (fr'.mvPolynomialEqAeval T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.mvPolynomialEqAeval haddImpl) hbij.1 T
  obtain ⟨m, hm, hms⟩ := IsogenyEstimates.C.submoduleToAffine E subfieldInProof (algebraMap E subfieldInProof) ⟨fr'.lam, hl⟩
  rw [← hordImpl]
  generalize fr'.mvPolynomialEqAeval T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (weierstrassCurveSubmodule fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E subfieldInProof) = (weierstrassCurveSubmodule fr'.lam).toAffine := by
      ext <;> simp [weierstrassCurveSubmodule, arrIdentity]
    have h' : (weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E subfieldInProof).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end IsogenyEstimates.F.IsSeparableTowerBotOfIsSeparableTheory

namespace IsogenyEstimates.F

open IsogenyEstimates.F.IsSeparableTowerBotOfIsSeparableTheory

theorem numberFieldIsGalois : NumberFieldWeierstrassCurveCondition_74 := by
  intro K _ _ W _ N T hS fr
  refine ⟨numberFieldInProof_4 fr T, isGaloisInProof_3 fr T, fun x hx => xMembership_39 fr T x hx, ?_⟩
  intro fr' hFrMembership
  have he : ∀ j, fr.e j ∈ KInProof fr T := fun j => evalNeZero_2 fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ KInProof fr T) → pointSubmodule (fr'.mvPolynomialEqAeval T) ∈ KInProof fr T →
      pointSubmodule_2 (fr'.mvPolynomialEqAeval T) ∈ KInProof fr T →
      ∃ (hl : fr'.lam ∈ KInProof fr T) (leRflLtPowSelf : (weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : KInProof fr T)).toAffine.Point),
        addOrderOf leRflLtPowSelf = N ∧ ((pointSubmodule leRflLtPowSelf : KInProof fr T) : AlgebraicClosure K) = pointSubmodule (fr'.mvPolynomialEqAeval T) ∧
          ((pointSubmodule_2 leRflLtPowSelf : KInProof fr T) : AlgebraicClosure K) = pointSubmodule_2 (fr'.mvPolynomialEqAeval T) := by
    intro fr' heImpl hx hy
    have hl : fr'.lam ∈ KInProof fr T := div_mem (sub_mem (heImpl 2) (heImpl 0)) (sub_mem (heImpl 1) (heImpl 0))
    obtain ⟨leRflLtPowSelf, h1, h2, h3⟩ := toAffineEqAddOrderOf (KInProof fr T) fr' T hl hx hy
    exact ⟨hl, leRflLtPowSelf, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hFrMembership
  rcases hFrMembership with rfl | rfl | rfl
  · exact key _ he (evalNeZero_2 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (evalNeZero_2 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (evalNeZero_2 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (evalNeZero_2 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (evalNeZero_2 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (evalNeZero_2 _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem infiniteGaloisFixedFieldFixing_2 : NumberFieldWeierstrassCurveCondition_91 := by
  intro K _ _ W _ N T hS fr n hn g hg
  have haddImpl : IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.NumberFieldWeierstrassCurveCondition_59 := fun K _ _ W _ fr => (IsogenyEstimates.C.addIdentityBijective K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (intermediateFieldAlgebraicClosure W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.univMembership_2 j)
  have finiteIndexInProof_21 : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← finiteIndexInProof_21]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (pointSubmodule Q))
    (IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.lamInProof_37 haddImpl hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n), g.eval (pointSubmodule S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.conj σ (IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.lamIdentity_29 fr σ he))
    (IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.bijOnConj haddImpl hS fr n σ he)
  intro Q _
  rw [IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory.pointSubmoduleIdentity_4]
  exact key _

end IsogenyEstimates.F
