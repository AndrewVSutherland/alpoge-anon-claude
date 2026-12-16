import P.EffectiveFaltingsCosets.AbelianChartTransfer.GroundNumberFieldCondition
import P.EffectiveFaltingsCosets.AbelianChartTransfer.CorollariesLogCotangentCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Hqhom
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent Arithmetic.V.EffectiveForm

namespace ResizeOfMulInvTheory

theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalIff_14 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.Point L}
    {x : Fin (r + 1) → L} (h : P.SrcCompatAevalIffTgtData x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h (LogForms.Point.repInProof P)
  rw [hx, aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem sizedInProof {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : Sized g θ p) : Sized g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, boundedDegree h hq, rfl⟩

theorem boundedDegree_51 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} {G : ω.GroupLaw} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.ArithmeticEffectiveFormCondition_3 g θ) :
    G.ArithmeticEffectiveFormCondition_3 g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, boundedDegree h hq, e⟩

theorem addBound_9 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) : g ≤ G g := (hJImpl.1.valuationStrictBound_2 g).le

theorem liftLeRflLe {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (ClosedConditionDimCondition.lift (i := 0) hJImpl).le (i := 2) le_rfl (by norm_num)

theorem addBound_111 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := hJImpl.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (ClosedConditionDimCondition.lift (i := 0) hJImpl).le (hG.powBoundInProof_4 (hG.add_memInProof h1 h2)) (by norm_num)

theorem addBound_362 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := hJImpl.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.powBoundInProof_4 (hG.add_memInProof h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (ClosedConditionDimCondition.lift (i := 0) hJImpl).le (hG.mulLeMax h4 h3) (by norm_num)

variable {K : Ground} {A : AbelianVariety K} {r : ℕ} {c : A.Charts (r + 1)}

theorem aevalIdentity_60 (aevalAevalInProof : GroundAbelianVarietyCondition) (presentation : DependentEqnMvPolynomialDependent) (abelianSetting : SpaceIsOpenCondition_5)
    {G : ℕ → ℕ} (resize : MvPolynomialLawCondition_3 G) [NumberField K] {g : ℕ} {θ : K} (hc : c.GenCardCondition g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : LogForms ρ) (G₁ : ω.GroupLaw)
      (f : Additive (A.Point (algebraMap K Algebraic)) ≃+ G₁.Point Algebraic) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), Homogeneous ρ ∧ ω.ValuationIdentityElimCondition ∧ ω.Closed ∧
      (∀ b, ω.Λ b = ∅) ∧ IntermediateFieldAdjoinCondition_2 (G g) θ ρ ω ∧ G₁.ArithmeticEffectiveFormCondition_3 g θ ∧ ω.IntermediateFieldAdjoinCondition_4 o ζ ∧
      ∀ P x, (f (.ofMul P)).SrcCompatAevalIffTgtData x ↔ c.EtaleCoordinates_2 P x := by
  obtain ⟨hadj, hexc, m, n, ρ, law, hsize, hρ, hLogEqS, hLawHsize, hPowEqMatrix, hdefImpl⟩ := hc
  obtain ⟨n₀, ρ₀, dimInProof_29, G₀, f₀, hOneBound_25, hOfMulToMul_2, hOfMulToMul_3, hRestrictScalarsEqBy, hf₀⟩ :=
    SubgroupOfCondition_2.mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  have hirr := SubgroupOfCondition.algebraicInProof abelianSetting hOneBound_25 hRestrictScalarsEqBy hf₀
  obtain ⟨L, _, _, o, ζ, hIdealIdentity_8, hAevalEqSubtype, hAlgebraic, hζ⟩ := SubgroupOfCondition.ncardEqAlgebraMap (E := Algebraic) hOneBound_25 hirr
  have hgen : dimInProof_29.IntermediateFieldAdjoinCondition_4 o ζ := SubgroupOfCondition.formsInProof_4 hOneBound_25 hRestrictScalarsEqBy hIdealIdentity_8 hAevalEqSubtype hAlgebraic
    fun q m hq => SubgroupOfCondition.aevalEqZero_10 hOneBound_25 hirr hIdealIdentity_8 hζ hq
  haveI : IsAlgClosure K Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : UltrafilterTendstoTendstoCharZero := @UltrafilterTendstoTendstoCharZero.mk K _ _ r (Fin n₀) ρ₀ hOneBound_25 dimInProof_29 G₀ hOfMulToMul_2 hOfMulToMul_3 Algebraic _ _ _
  have hback : ∀ (p : G₀.Point Algebraic) x, p.SrcCompatAevalIffTgtData x → c.EtaleCoordinates_2 (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have hOfMulToMul : S.MvPolynomialIsHomogeneousCondition_23 ρ := fun q e hq => by
    rw [← hdefImpl q e hq]
    constructor
    · intro h P y hy
      exact (aevalIff_14 ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (hback p _ (LogForms.Point.repInProof p))
  have hframesInProof : ∀ (P Q : S.G.Point S.E) x y, P.SrcCompatAevalIffTgtData x → Q.SrcCompatAevalIffTgtData y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := hPowEqMatrix _ _ x y (Set.subset_univ _) (Set.subset_univ _) (hback P x hP) (hback Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, hAtomEqZero, hSubmoduleSize, cardInProof_133, hdata, hHdata_2, hGenusEqCardLe, he⟩ :=
    resize S hRestrictScalarsEqBy L o ζ hgen g m n θ ρ law hadj hexc hsize hρ hOfMulToMul hLogEqS hLawHsize hframesInProof
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, hAtomEqZero, hSubmoduleSize, cardInProof_133, hdata, hHdata_2,
    hGenusEqCardLe, fun P x => (he _ x).trans (hf₀ P x)⟩

end ResizeOfMulInvTheory

end AbelianSetting
