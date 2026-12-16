import P.PointedCurveHeights.CurvesDiscsAndForms.AckCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.GenusCondition2
import P.PointedCurveHeights.CurvesDiscsAndForms.OddNatDegreeCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.PosRed
import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurveBound
import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood MilnorWood.Field MilnorWood.SharpnessExamples Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : EffectiveCaseTorsionCondition) (U : TopFilterValuesRatFuncDimensionData) {g n r : ℕ} {ε a b B : ℝ}

abbrev idealNeZero (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem logBound_196 (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', idealNeZero S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem distIdentity_53 (S : Finset (FinitePlace F)) : bound (idealNeZero S) (1 + ε) (1 + ε) B =
    (1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← finitePlaceEqImage, mul_add (1 + ε)]

include T

theorem valuationIff_99 {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ idealNeZero S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.valuationSubringInProof_16 F w.maximalIdeal c).symm

include U

theorem genusNotMemGoodReduction {C : SmoothCurve F} {x : C.Point} {j : C.field →ₐ[F] F⸨X⸩} (hx : OrderLocalRingCondition x j) (pos : 0 < C.genus)
    {S : Finset (FinitePlace F)} (good : C.PrimeIsDedekindDomainCondition (idealNeZero S)) :
    IsPointedCurve C.genus (regularOff j) ∧ ∀ w ∉ S, GoodReduction C.genus (regularOff j) w.1 :=
  ⟨(U.topFilter_2 F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (valuationIff_99 T S fun w O hO => (U.ratFunc_32 F C x w O hO).2 j pos hx).1 good⟩

theorem goodLogBound_3 (pos : 0 < g) (h : PointHeightAt g r ε B) : DiscHeightAt g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := logBound_196 S
  exact distIdentity_53 S ▸ h F hr _ S (genusNotMemGoodReduction T U hx pos good).1 (genusNotMemGoodReduction T U hx pos good).2

theorem goodLogBound (pos : 0 < g) (h : NumberFieldFinrankCondition_49 g r a b B) : HeightWith g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := logBound_196 S
  exact finitePlaceEqImage S ▸ h F E hr _ S (genusNotMemGoodReduction T U hx pos good).1 (genusNotMemGoodReduction T U hx pos good).2 m hm

omit U in
theorem submatrixIdentity_5 {C : SmoothCurve F} {x : C.Point} {j : C.field →ₐ[F] F⸨X⸩} (hx : OrderLocalRingCondition x j) (c : regularOff j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.szpiroCount_3 F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem idealIdentity_3 {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : OrderLocalRingCondition P.x j) {I : Ideal (regularOff j)}
    (hI : P.SubalgebraCondition_2 j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (regularOff j ⧸ I) = P.degree := by
  obtain ⟨-, I', hI', h⟩ := U.topFilter_2 F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (submatrixIdentity_5 T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem goodLogBound_2 (pos : 0 < g) (h : DivisorHeightAt g n r ε B) : PairHeightAt g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := logBound_196 S
  obtain ⟨ne, idealMembership, deg⟩ := idealIdentity_3 T U hx hI
  exact distIdentity_53 S ▸ h F hr _ I S (U.topFilter_2 F P j hx).1 ne idealMembership deg
    ((valuationIff_99 T S fun w O hO => (U.topFilter_4 F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem algebraMapIffIsLocalRing {C : SmoothCurve F} {y : C.X} {f : C.field} {c : F} (h : VanishesAt y (f - algebraMap F _ c)) :
    VanishesAt y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem injGood (pos : 0 < g) (h : NumberFieldFinrankCondition_149 g n r ε B) : PoleHeightAt g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := logBound_196 S
  obtain ⟨aevalEqAlgebraMap, I, hI, -⟩ := U.topFilter_2 F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := submatrixIdentity_5 T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, algebraMapIffIsLocalRing (val _ f c hf)]
  exact distIdentity_53 S ▸ h F E hr _ χ S aevalEqAlgebraMap inj' ((valuationIff_99 T S fun w O hO =>
    ((U.topFilter_4 F P w O hO).1 j I pos hx hI).trans (U.finrankBoundIffToSubring F _ n _ χ I w inj' mem)).1 good)

theorem goodLogBound_4 (bGt : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (h0 : 0 ≤ ε) (h : NumberFieldFinrankCondition_190 n r ε B) :
    LineHeightWith n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := logBound_196 S
  have sep := (((U.topFilter F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (valuationIff_99 T S fun w O hO => (U.topFilter_4 F P w O hO).2 u f hu).1 good
  have le := (bGt.1 F {w | ¬ MvPolynomialSubtypeCondition f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (distIdentity_53 S ▸ ?_)
  gcongr

theorem finrankLeLog_10 (h : LineHeightWith n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ MvPolynomialSubtypeCondition f w}.Finite) :
    diffHeight α / finrank F E ≤ a * primeSum {w | ¬ MvPolynomialSubtypeCondition f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.topFilter F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((valuationIff_99 T fin.toFinset fun w O hO => (U.topFilter_4 F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← finitePlaceEqImage, Set.Finite.coe_toFinset] at this

omit T U in
theorem addSubgroupInProof_10 {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem separableCondition_2 (bGt : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (h₁ : MilnorWood.NumberFieldInjectiveCondition) (h₂ : NumberFieldFinrankCondition_89) : SeparableCondition := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, factorialBound, le⟩ := H _
    have := finrankLeLog_10 T U h (by simp) inj hf fin
    exact factorialBound.not_gt (addSubgroupInProof_10 (B₁ := B) hc (bGt.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, factorialBound, small, le⟩ := H _
    have := finrankLeLog_10 T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine factorialBound.not_gt (addSubgroupInProof_10 (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(bGt.1 F {w | ¬ MvPolynomialSubtypeCondition f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem posIdealMembership (back : LaurentSeriesOrderTheory.NumberFieldSubalgebraCondition_9) (matrixInProof_15 : NumberFieldSubalgebraCondition_16) (h : MilnorWood.IntermediateFieldAlgebraicClosure) : NumberFieldPairCondition_8 := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, aevalEqAlgebraMap, -, -, ⟨ne, idealMembership, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.pNeNatDegree_2 back pos aevalEqAlgebraMap
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.topFilter_5 F C x j I hx ne idealMembership
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (idealIdentity_3 T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.szpiroCount_3 F P.C).1 P.x
    obtain ⟨aevalEqAlgebraMap, I, hI, ne, idealMembership, -⟩ := U.topFilter_2 F P j hx
    exact ⟨_, (valuationIff_99 T ((matrixInProof_15 F _ _ pos aevalEqAlgebraMap).2 I ne idealMembership).toFinset fun w O hO =>
      (U.topFilter_4 F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end Arithmetic.SmoothCurve
