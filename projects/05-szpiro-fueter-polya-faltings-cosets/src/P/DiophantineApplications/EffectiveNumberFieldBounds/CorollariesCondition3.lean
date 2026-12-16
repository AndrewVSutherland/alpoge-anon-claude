module
public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Module Arithmetic.V.EffectiveForm

def ValuationConditionCardCondition (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (iterate99Pow G j)

variable {G : ℕ → ℕ}

theorem liftInProof_14 (hG : ValuationCondition G) {i j : ℕ} (hij : i < j) :
    Lift (iterate99Pow G i) (iterate99Pow G j) :=
  hG.liftInProof_6 i (hG.factorialBound_2 hij)

theorem eBound_2 (hG : ValuationCondition G) (j b : ℕ) : G b ≤ iterate99Pow G j b :=
  hG.factorialBound_2 (Nat.zero_le j) b

theorem ValuationConditionCardCondition.polynomialIdentity_2 (hG : ValuationCondition G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (iterate99Pow G k) G' → P G') : ValuationConditionCardCondition G (k + 1) P :=
  fun _ hj => h _ (liftInProof_14 hG hj)

theorem eBoundLift (h₁ : LiftRangeConditionCondition_2) (h₂ : LiftRangeConditionCondition) (h₃ : LiftCondition_162)
    (h₄ : LiftCondition_129) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : CastRingHomSeparableCondition_11 C) :
    ValuationConditionCardCondition (boxSumStep C) 4 IsPrimitiveNatDegreeCondition := by
  have hG := valuationCondition_10 C
  have a₀ := leRflNatDegree hC (eBound_2 hG 0)
  have a₁ := h₁ _ _ (liftInProof_14 hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (liftInProof_14 hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (liftInProof_14 hG (by norm_num : 2 < 3)) a₂
  exact ValuationConditionCardCondition.polynomialIdentity_2 hG 3 fun _ h => h₄ _ _ h a₃

theorem liftLeRfl_2 (h₁ : LiftRangeConditionCondition_2) (h₂ : LiftRangeConditionCondition) (h₃ : LiftCondition_162)
    (h₄ : LiftCondition_129) (h₅ : CorollariesCondition_152) (h₆ : CorollariesCondition_228)
    (h₇ : LiftCondition_176) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : CastRingHomSeparableCondition_11 C) :
    (MonicPowerfulValuesBound (valueRunBound C) ∧ BuchiBound (valueRunBound C 2)) ∧
      MonicPowerValuesBound (valueRunBound C) ∧
        SeparableSquareValuesBound (valueRunBound C) ∧ CubicSquareProgressionBound (valueRunBound C 3) :=
  have h := eBoundLift h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (liftInProof_14 (valuationCondition_10 C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def CorollariesCondition_461 (G : ℕ → ℕ) : Prop :=
  NumberFieldOpensConditionCondition G ∧ NumberFieldOpensConditionCondition_3 G ∧ NumberFieldOpensConditionCondition_2 G ∧ DivisorsCardCondition_2 G ∧ NumberFieldFinrankCondition_213 G ∧
    NumberFieldFinrankCondition_174 G ∧ TopologicalSpaceDimCondition G ∧ NumberFieldMvPolynomialCondition_49 G

theorem liftPolynomialIdentity (liftInProof_65 : NumberFieldAevalCondition) (liftInProof_53 : NumberFieldMatrixCondition_27)
    (liftInProof_50 : NumberFieldMultisetCondition)
    (liftCondition_226 : LiftCondition_149) (liftCondition_231 : LiftCondition_198)
    (liftCondition_240 : LiftCondition_160)
    (liftCondition_218 : LiftCondition_103) (liftCondition_233 : LiftCondition_68)
    (liftInProof_44 : ModelConditionCondition_2)
    (liftCondition_219 : LiftCondition_101) (hG : ValuationCondition G) : ValuationConditionCardCondition G 2 CorollariesCondition_461 := by
  have l := liftInProof_14 hG (by norm_num : 0 < 1)
  refine ValuationConditionCardCondition.polynomialIdentity_2 hG 1 fun G' h => ?_
  have hc := liftCondition_231 _ _ h (liftCondition_226 _ _ l liftInProof_53)
  exact ⟨liftCondition_226 _ _ h liftInProof_53, hc.1, hc.2, liftCondition_240 _ _ h liftInProof_65
    liftInProof_50, liftCondition_218 _ _ h, liftCondition_233 _ _ h liftInProof_65
      (liftCondition_218 _ _ l),
    liftInProof_44 _ _ h (liftCondition_218 _ _ l), liftCondition_219 _ _ h⟩

theorem leRflPolynomialIdentityGt (liftInProof_62 : NumberFieldNatDegreeCondition_2) (liftInProof_65 : NumberFieldAevalCondition)
    (liftInProof_57 : LiftNumberFieldCondition_4)
    (hG : ValuationCondition G) (hT : ValuationConditionCardCondition G 2 CorollariesCondition_461) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : CastRingHomSeparableCondition_27 F (iterate99Pow G 2) g) :
    ValuationConditionCardCondition G 3 fun G' => OpensConditionSeparableCondition F G' g :=
  have h := hT 2 le_rfl
  ValuationConditionCardCondition.polynomialIdentity_2 hG 2 fun _ l => liftInProof_57 _ _ l liftInProof_62 liftInProof_65 h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def CorollariesCondition_529 (G : ℕ → ℕ) : Prop := NumberFieldFinrankCondition_284 G ∧ NumberFieldPolynomialCondition_22 G ∧ NumberFieldPolynomialCondition_25 G

theorem jumpInProof_20 (liftInProof_40 : NumberFieldHeightOneSpectrum_12) (liftInProof_59 : NumberFieldMvPolynomialCondition_37)
    (liftCondition_219 : LiftCondition_101)
    (liftInProof_56 : NumberFieldMvPolynomialCondition_87) (liftCondition_242 : LiftCondition_135) (liftCondition_227 : LiftCondition_143)
    (liftCondition_250 : LiftCondition_163)
    (liftInProof_47 : MvPolynomialCondition_26) (liftInProof_60 : CorollariesCondition_136) (liftCondition_221 : LiftCondition_140)
    (liftCondition_223 : LiftCondition_173)
    (hG : ValuationCondition G) (hT : ValuationConditionCardCondition (jump (jump G)) 2 CorollariesCondition_461) :
    ValuationConditionCardCondition (jump (jump G)) 5 CorollariesCondition_529 := by
  have hJImpl := hG.jumpImpl.jumpImpl
  have hc : NumberFieldMvPolynomialCondition_49 (jump G) := liftCondition_219 G _ (ClosedConditionDimCondition.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := liftInProof_60 (jump G) _ ⟨hG.jumpImpl, eBound_2 hJImpl 4⟩ liftInProof_56 hc
  have a₃ := liftCondition_242 _ _ (liftInProof_14 hJImpl (by norm_num : 2 < 3)) liftInProof_56
    (hT 2 le_rfl).1
  have a₄ := liftCondition_227 _ _ (liftInProof_14 hJImpl (by norm_num : 3 < 4)) liftInProof_59 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact ValuationConditionCardCondition.polynomialIdentity_2 hJImpl 4 fun _ l =>
    ⟨liftCondition_250 _ _ l a₄ hp, liftCondition_221 _ _ l liftInProof_40 liftInProof_47 hi hd hb hq,
      liftCondition_223 _ _ l liftInProof_40 liftInProof_47 hi hd hb hq⟩

theorem jumpLift_3 (liftInProof_62 : NumberFieldNatDegreeCondition_2) (liftInProof_65 : NumberFieldAevalCondition)
    (liftInProof_57 : LiftNumberFieldCondition_4)
    (liftInProof_45 : NumberFieldHeightOneSpectrum_67) (liftInProof_46 : NumberFieldPolynomialCondition_26)
    (liftInProof_55 : NumberFieldAlgebraicClosureCondition_3)
    (liftInProof_63 : NumberFieldAlgebraicClosureCondition) (liftInProof_49 : LiftNumberFieldCondition_2)
    (liftInProof_48 : LiftNumberFieldCondition_5)
    (liftInProof_54 : LiftNumberFieldCondition_3) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : ValuationConditionCardCondition (jump (jump (boxSumStep A))) 2 CorollariesCondition_461)
    (hO : ValuationConditionCardCondition (jump (jump (boxSumStep A))) 5 CorollariesCondition_529)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : CastRingHomSeparableCondition_27 F (iterate99Pow (jump (jump (boxSumStep A))) 2) g) :
    FormConditionCondition_2 F g (jumpInProof_5 A g) ∧ FormConditionCondition F g (jumpInProof_5 A g) := by
  have hJImpl := (valuationCondition_10 A).jumpImpl.jumpImpl
  have hr := liftInProof_49 _ _ (liftInProof_14 hJImpl (by norm_num : 3 < 5)) liftInProof_62 F g
    (leRflPolynomialIdentityGt liftInProof_62 liftInProof_65 liftInProof_57 hJImpl hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := liftInProof_14 hJImpl (by norm_num : 5 < 9)
  exact ⟨liftInProof_48 _ _ l liftInProof_65 liftInProof_45 liftInProof_46 he hl g F hF hr,
    liftInProof_54 _ _ l liftInProof_65 liftInProof_45 liftInProof_55 liftInProof_63 he
      hl ho g F hF hr⟩

theorem jumpBound_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    boxSumStep A b ≤ iterate99Pow (jump (jump (boxSumStep A))) j b :=
  have hG := valuationCondition_10 A
  ((hG.xLeJump b).trans (hG.jumpImpl.xLeJump b)).trans (eBound_2 hG.jumpImpl.jumpImpl j b)

theorem liftGt_6 (liftInProof_42 : NumberFieldCondition_16) (liftInProof_65 : NumberFieldAevalCondition)
    (liftInProof_64 : CorollariesCondition_46)
    (liftCondition_248 : LiftCondition_42) (liftCondition_237 : LiftCondition_142)
    (liftCondition_232 : LiftCondition_134)
    (liftCondition_224 : LiftCondition_145) (hG : ValuationCondition G) (hR : CastRingHomSeparableCondition_25 (iterate99Pow G 0)) :
    ValuationConditionCardCondition G 4 fun G' => CorollariesCondition_103 G' ∧ MetricSphereCondition_2 G' := by
  have a₁ := liftInProof_64 _ _ (liftInProof_14 hG (by norm_num : 0 < 1)) liftInProof_65
    liftInProof_42 hR
  have a₂ := liftCondition_248 _ _ (liftInProof_14 hG (by norm_num : 1 < 2)) a₁
  have l := liftInProof_14 hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨liftCondition_232 _ _ (liftInProof_14 hG (by omega)) a₂,
    liftCondition_224 _ _ (liftInProof_14 hG hj) (liftCondition_237 _ _ l)
      (liftCondition_232 _ _ l a₂)⟩

theorem liftLeRfl (liftInProof_62 : NumberFieldNatDegreeCondition_2)
    (liftInProof_42 : NumberFieldCondition_16)
    (liftInProof_65 : NumberFieldAevalCondition) (liftInProof_40 : NumberFieldHeightOneSpectrum_12) (liftInProof_53 : NumberFieldMatrixCondition_27)
    (liftInProof_50 : NumberFieldMultisetCondition)
    (liftInProof_59 : NumberFieldMvPolynomialCondition_37) (liftInProof_57 : LiftNumberFieldCondition_4) (liftInProof_52 : LiftNumberFieldCondition)
    (liftInProof_41 : UnivGcdCondition_4)
    (liftCondition_235 : LiftCondition_157) (liftCondition_244 : LiftCondition_206)
    (liftCondition_225 : LiftCondition_167)
    (liftCondition_245 : LiftCondition_166) (liftCondition_251 : LiftCondition_80)
    (liftCondition_241 : LiftCondition_182)
    (liftCondition_252 : LiftCondition_130) (liftInProof_51 : CorollariesCondition_198)
    (liftInProof_61 : StarRingEndCondition_2)
    (liftCondition_239 : LiftCondition_180) (liftInProof_58 : LiftCollinearConditionCondition_2)
    (hG : ValuationCondition G)
    (hT : ValuationConditionCardCondition G 2 CorollariesCondition_461)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], FinrankDiscrCondition_3 g F →
      CastRingHomSeparableCondition_27 F (iterate99Pow G 2) g) : ValuationConditionCardCondition G 8 CollinearCondition := by
  have l₃ := liftInProof_14 hG (by norm_num : 3 < 4)
  have l₄ := liftInProof_14 hG (by norm_num : 4 < 5)
  have l₅ := liftInProof_14 hG (by norm_num : 5 < 6)
  have a₄ : NumberFieldCardConditionCondition (iterate99Pow G 4) := fun g F _ _ hF =>
    liftInProof_52 _ _ l₃ liftInProof_50 F g
      (leRflPolynomialIdentityGt liftInProof_62 liftInProof_65 liftInProof_57 hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := liftCondition_225 _ _ l₄ a₄ (liftCondition_235 _ _ l₃ liftInProof_40)
    (liftCondition_244 _ _ l₃ liftInProof_41 liftInProof_59)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := liftCondition_241 _ _ l₅ liftInProof_65 (liftCondition_245 _ _ l₄ liftInProof_53) a₅
    (liftCondition_251 _ _ l₄ liftInProof_59 (hT 4 (by norm_num)).1) hd hq
  have a₇ := liftCondition_239 _ _ (liftInProof_14 hG (by norm_num : 6 < 7))
    (liftInProof_51 liftInProof_42) liftInProof_61
      (liftCondition_252 _ _ l₅ liftInProof_42) a₆
  exact ValuationConditionCardCondition.polynomialIdentity_2 hG 7 fun _ l => liftInProof_58 _ _ l a₇

theorem polynomialIdentityLift (liftCondition_237 : LiftCondition_142)
    (liftInProof_43 : LiftCollinearConditionCondition)
    (liftInProof_66 : CollinearConditionCondition) (liftCondition_249 : LiftCondition_193)
    (liftCondition_246 : LiftCondition_136)
    (liftCondition_229 : LiftCondition_202) (hG : ValuationCondition G)
    (hF : ValuationConditionCardCondition G 4 fun G' => CorollariesCondition_103 G' ∧ MetricSphereCondition_2 G')
    (hC : ValuationConditionCardCondition G 8 CollinearCondition) :
    AnchoredLineCircleOrHeight (iterate99Pow G 12) ∧ AnchoredLineCircleOrCard (iterate99Pow G 12) ∧
      AnchoredOnAlgebraicCurve (iterate99Pow G 12) ∧ AnchoredPorous (iterate99Pow G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : ValuationConditionCardCondition G 9 AnchoredLineCircleOrHeight := ValuationConditionCardCondition.polynomialIdentity_2 hG 8 fun _ l =>
    (liftInProof_66 _).2
    (liftInProof_43 _ _ l (liftCondition_237 _ _ (liftInProof_14 hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : ValuationConditionCardCondition G 10 AnchoredLineCircleOrCard :=
    ValuationConditionCardCondition.polynomialIdentity_2 hG 9 fun _ l => liftCondition_249 _ _ l (a₉ 9 le_rfl)
  have l := liftInProof_14 hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), liftCondition_246 _ _ l (a₁₀ 10 le_rfl),
    liftCondition_229 _ _ l (a₁₀ 10 le_rfl)⟩

end Corollaries.EffectiveNumberFieldBounds
