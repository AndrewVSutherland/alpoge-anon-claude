module
public import P.DiophantineApplications.BoundedHeightCurvePoints.SpecAdjoinRoot

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField Arithmetic.V

open AdjoinRootEquivAdjoinSymmApplyGenTheory in
theorem hstepHG : DualConditionErrCondition_3 := by
  intro hstepImpl k _ _ G G' ⟨E, _, _, t, y, s, w, hG, hG'⟩
  classical
  obtain ⟨P₁, Q₁, hQ₁, ht⟩ := evalDistinct_3 (show t ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₂, Q₂, hQ₂, hy⟩ := evalDistinct_3 (show y ∈ k⟮s, w⟯ by rw [hG'.adjoin_eq]; exact mem_top)
  obtain ⟨P₃, Q₃, hLeMaxRightIdentity_6, hs⟩ := evalDistinct_3 (show s ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  obtain ⟨P₄, Q₄, hSubfield_7, hw⟩ := evalDistinct_3 (show w ∈ k⟮t, y⟯ by rw [hG.adjoin_eq]; exact mem_top)
  have hl : aeval t G.leadingCoeff ≠ 0 := mvPolynomialNeZero hG.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG.natDegree_pos))
  have hl' : aeval s G'.leadingCoeff ≠ 0 := mvPolynomialNeZero hG'.transcendental
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hG'.natDegree_pos))
  have hd := derivativeNeZero hG'
  obtain ⟨Γ₂, B₂, hB₂, -, hHstepHG⟩ := hstepImpl k E G' s w 0 hG'
    {t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹}
  obtain ⟨Γ₁, B₁, hB₁, -, hHstep_5⟩ := hstepImpl k E G t y 0 hG
    {t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹}
  refine ⟨Γ₁ ∪ Γ₂ ∪ (supportBiUnion G ∪ supportBiUnion G' ∪ supportBiUnion (derivative G') ∪ supportBiUnion (C G.leadingCoeff) ∪
    supportBiUnion (C G'.leadingCoeff) ∪ supportBiUnion P₁ ∪ supportBiUnion Q₁ ∪ supportBiUnion P₂ ∪ supportBiUnion Q₂ ∪ supportBiUnion P₃ ∪ supportBiUnion Q₃ ∪
    supportBiUnion P₄ ∪ supportBiUnion Q₄), ?_⟩
  intro F _ wittVector_4 hdefImpl K _ _ t₁ y₁ hmodImpl
  have hc : ∀ P : k[X][X], (∀ c ∈ supportBiUnion P, c ∈ Γ₁ ∪ Γ₂ ∪ (supportBiUnion G ∪ supportBiUnion G' ∪ supportBiUnion (derivative G') ∪
      supportBiUnion (C G.leadingCoeff) ∪ supportBiUnion (C G'.leadingCoeff) ∪ supportBiUnion P₁ ∪ supportBiUnion Q₁ ∪ supportBiUnion P₂ ∪ supportBiUnion Q₂ ∪
      supportBiUnion P₃ ∪ supportBiUnion Q₃ ∪ supportBiUnion P₄ ∪ supportBiUnion Q₄)) → ∀ i j, (P.coeff i).coeff j ∈ wittVector_4.A :=
    fun P hP => coeffMemS_2 P fun c hc => hdefImpl.1 c (hP c hc)
  have cG := hc G (by intro c hc; simp [hc])
  have computableInProof_144 := hc G' (by intro c hc; simp [hc])
  have continuousGtFderiv := hc (derivative G') (by intro c hc; simp [hc])
  have cl : ∀ j, G.leadingCoeff.coeff j ∈ wittVector_4.A := fun j => by
    simpa using hc (C G.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have hContinuousEqContinuousOfFinite : ∀ j, G'.leadingCoeff.coeff j ∈ wittVector_4.A := fun j => by
    simpa using hc (C G'.leadingCoeff) (by intro c hc; simp [hc]) 0 j
  have c₁ := hc P₁ (by intro c hc; simp [hc])
  have d₁ := hc Q₁ (by intro c hc; simp [hc])
  have c₂ := hc P₂ (by intro c hc; simp [hc])
  have d₂ := hc Q₂ (by intro c hc; simp [hc])
  have c₃ := hc P₃ (by intro c hc; simp [hc])
  have d₃ := hc Q₃ (by intro c hc; simp [hc])
  have c₄ := hc P₄ (by intro c hc; simp [hc])
  have rationalInProof_4 := hc Q₄ (by intro c hc; simp [hc])
  obtain ⟨z, hZMembership_4, hzO, hzt, hzy, -⟩ := hHstep_5 K (push K wittVector_4) ⟨fun g hg => hdefImpl.1 g (by simp [hg]), hdefImpl.2⟩ t₁ y₁
    (by rw [specIdentity_22, polynomialEqEval_5]; exact hmodImpl.root)
    (by rw [supportMonomialIdentity_24, eval_map, ← aeval_def]; exact mvPolynomialNeZero hmodImpl.transcendental (valueNeZero_147 wittVector_4 hB₁))
  have onePointSubfield : ∀ x ∈ ({t, y, s, w, (Q₁.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹,
      (Q₂.eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval s G'.leadingCoeff)⁻¹} : Finset E), x ∈ z.A :=
    hZMembership_4.1
  set s₁ := z.val s with hs₁
  set w₁ := z.val w with hw₁
  have ev : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ wittVector_4.A) → ∀ a b : E, a ∈ z.A → b ∈ z.A →
      _ := fun P hP a b ha hb => evalEqSpec_2 hzO P hP ha hb
  have ht₁ : t₁ = (spec wittVector_4 P₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec wittVector_4 Q₁).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₁ d₁ s w (onePointSubfield s (by simp)) (onePointSubfield w (by simp))
    rw [← hzt, mvPolynomialIdentity_17 z (onePointSubfield t (by simp)) hQ.1 (onePointSubfield _ (by simp)) hQ₁ ht,
      (ev P₁ c₁ s w (onePointSubfield s (by simp)) (onePointSubfield w (by simp))).2, hQ.2]
  have hy₁ : y₁ = (spec wittVector_4 P₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ /
      (spec wittVector_4 Q₂).eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ := by
    have hQ := ev Q₂ d₂ s w (onePointSubfield s (by simp)) (onePointSubfield w (by simp))
    rw [← hzy, mvPolynomialIdentity_17 z (onePointSubfield y (by simp)) hQ.1 (onePointSubfield _ (by simp)) hQ₂ hy,
      (ev P₂ c₂ s w (onePointSubfield s (by simp)) (onePointSubfield w (by simp))).2, hQ.2]
  have hSpecIdentity_2 : s₁ = (spec wittVector_4 P₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec wittVector_4 Q₃).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₃ d₃ t y (onePointSubfield t (by simp)) (onePointSubfield y (by simp))
    rw [hs₁, mvPolynomialIdentity_17 z (onePointSubfield s (by simp)) hQ.1 (onePointSubfield _ (by simp)) hLeMaxRightIdentity_6 hs,
      (ev P₃ c₃ t y (onePointSubfield t (by simp)) (onePointSubfield y (by simp))).2, hQ.2, hzt, hzy]
  have hSpecIdentity_5 : w₁ = (spec wittVector_4 P₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ /
      (spec wittVector_4 Q₄).eval₂ (aeval t₁ : F[X] →ₐ[F] K).toRingHom y₁ := by
    have hQ := ev Q₄ rationalInProof_4 t y (onePointSubfield t (by simp)) (onePointSubfield y (by simp))
    rw [hw₁, mvPolynomialIdentity_17 z (onePointSubfield w (by simp)) hQ.1 (onePointSubfield _ (by simp)) hSubfield_7 hw,
      (ev P₄ c₄ t y (onePointSubfield t (by simp)) (onePointSubfield y (by simp))).2, hQ.2, hzt, hzy]
  have oneLeExpExp : (spec wittVector_4 G').eval₂ (aeval s₁ : F[X] →ₐ[F] K).toRingHom w₁ = 0 := by
    rw [← (ev G' computableInProof_144 s w (onePointSubfield s (by simp)) (onePointSubfield w (by simp))).2, hG'.root, valueEqZero_2]
  have hlc : aeval s₁ (supportMonomial_8 wittVector_4 G'.leadingCoeff) ≠ 0 := by
    have h := aevalIdentity_388 hzO _ hContinuousEqContinuousOfFinite (onePointSubfield s (by simp))
    rw [← h.2]
    exact valuationNeZero z h.1 (onePointSubfield _ (by simp)) hl'
  have hnatImpl : (spec wittVector_4 G').natDegree = G'.natDegree :=
    specEqNatDegree wittVector_4 fun h => hlc (by rw [h, map_zero])
  have hSpecNeWittVector : (spec wittVector_4 G').map (aeval s₁ : F[X] →ₐ[F] K).toRingHom ≠ 0 := specNeZero wittVector_4 _ hlc
  have hmapS : (spec wittVector_4 G').map (aevalAdjoinSimple_3 s₁) ≠ 0 :=
    specNeZero wittVector_4 _ fun h => hlc (by rw [← aevalIdentity_203, h]; rfl)
  have htrImpl : Transcendental F s₁ :=
    transcendentalInProof_25 (spec wittVector_4 G') (spec wittVector_4 P₁) (spec wittVector_4 Q₁) hSpecNeWittVector oneLeExpExp (ht₁ ▸ hmodImpl.transcendental)
  have hmem : ∀ x ∈ ({s₁, w₁} : Set K), x ∈ F⟮s₁, w₁⟯ := fun x hx => subset_adjoin F _ hx
  have hadj : F⟮s₁, w₁⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hmodImpl.adjoin_eq, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h1 := hmem s₁ (by simp)
    have h2 := hmem w₁ (by simp)
    exact ⟨ht₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _),
      hy₁ ▸ div_mem (eval₂_mem h1 h2 _) (eval₂_mem h1 h2 _)⟩
  have hint := isIntegralInProof_4 hmapS oneLeExpExp
  refine ⟨s₁, w₁, htrImpl, hadj, oneLeExpExp, hnatImpl ▸ hG'.natDegree_pos, ?_⟩
  rw [finrankIdentity_3 hadj hint]
  refine le_antisymm ?_ (minpolyBound_2 hmapS oneLeExpExp)
  let ι := algebraMap K (AlgebraicClosure K)
  have hAlgebraMapIdentity_50 : ∀ c : F, ι (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c :=
    fun c => (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) c).symm
  have hIsUnitEqMapNeZeroIff : Transcendental F (ι s₁) := fun ⟨p, hp, h0⟩ =>
    htrImpl ⟨p, hp, ι.injective (by rw [mvPolynomialIdentity_18 ι hAlgebraMapIdentity_50, h0, map_zero])⟩
  have hAevalDistinct_46 : (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom (supportMonomial_8 wittVector_4 G'.leadingCoeff) ≠ 0 := by
    change aeval (ι s₁) _ ≠ 0
    rw [← mvPolynomialIdentity_18 ι hAlgebraMapIdentity_50]
    exact (_root_.map_ne_zero ι).mpr hlc
  have hNatDegreeMapOfLeadingCoeffNeZero := natDegree_map_of_leadingCoeff_ne_zero (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom
    (show _ ≠ 0 by rw [leadingCoeff, hnatImpl, specEqCoeff]; exact hAevalDistinct_46)
  rw [← hNatDegreeMapOfLeadingCoeffNeZero]
  refine (natDegreeBound_26 (specNeZero wittVector_4 _ hAevalDistinct_46)
    (Polynomial.map_ne_zero (f := ι.comp (algebraMap F⟮s₁⟯ K)) (minpoly.ne_zero hint)) fun w' hw' => ?_).trans (natDegree_map_le)
  have hw'' : (spec wittVector_4 G').eval₂ (aeval (ι s₁) : F[X] →ₐ[F] AlgebraicClosure K).toRingHom w' = 0 := by
    rwa [IsRoot, eval_map] at hw'
  obtain ⟨z', hAlgebraicClosurePush_3, hSuccIdentity_2, hAlgebraicClosurePush, hAlgebraicClosurePush_2, -⟩ := hHstepHG (AlgebraicClosure K) (push _ wittVector_4)
    ⟨fun g hg => hdefImpl.1 g (by simp [hg]), hdefImpl.2⟩ (ι s₁) w' (by rw [specIdentity_22, polynomialEqEval_5]; exact hw'')
    (by rw [supportMonomialIdentity_24, eval_map, ← aeval_def]; exact mvPolynomialNeZero hIsUnitEqMapNeZeroIff (valueNeZero_147 wittVector_4 hB₂))
  have hEvalAeval : ∀ x ∈ ({t, y, s, w, (Q₃.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹,
      (Q₄.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y)⁻¹, (aeval t G.leadingCoeff)⁻¹,
      ((derivative G').eval₂ (aeval s : k[X] →ₐ[k] E).toRingHom w)⁻¹} : Finset E), x ∈ z'.A := hAlgebraicClosurePush_3.1
  have evalEqZero_5 : ∀ P : k[X][X], (∀ i j, (P.coeff i).coeff j ∈ wittVector_4.A) → ∀ a b : E, a ∈ z'.A → b ∈ z'.A →
      _ := fun P hP a b ha hb => evalEqSpec_2 hSuccIdentity_2 P hP ha hb
  set t' := z'.val t
  set y'' := z'.val y
  have hOneLeMul_4 : (spec wittVector_4 G).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' = 0 := by
    rw [← (evalEqZero_5 G cG t y (hEvalAeval t (by simp)) (hEvalAeval y (by simp))).2, hG.root, valueEqZero_2]
  have hlt : aeval t' (supportMonomial_8 wittVector_4 G.leadingCoeff) ≠ 0 := by
    have h := aevalIdentity_388 hSuccIdentity_2 _ cl (hEvalAeval t (by simp))
    rw [← h.2]
    exact valuationNeZero z' h.1 (hEvalAeval _ (by simp)) hl
  have hsvImpl : ι s₁ = (spec wittVector_4 P₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec wittVector_4 Q₃).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := evalEqZero_5 Q₃ d₃ t y (hEvalAeval t (by simp)) (hEvalAeval y (by simp))
    rw [← hAlgebraicClosurePush, mvPolynomialIdentity_17 z' (hEvalAeval s (by simp)) hQ.1 (hEvalAeval _ (by simp)) hLeMaxRightIdentity_6 hs,
      (evalEqZero_5 P₃ c₃ t y (hEvalAeval t (by simp)) (hEvalAeval y (by simp))).2, hQ.2]
  have hwv : w' = (spec wittVector_4 P₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' /
      (spec wittVector_4 Q₄).eval₂ (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom y'' := by
    have hQ := evalEqZero_5 Q₄ rationalInProof_4 t y (hEvalAeval t (by simp)) (hEvalAeval y (by simp))
    rw [← hAlgebraicClosurePush_2, mvPolynomialIdentity_17 z' (hEvalAeval w (by simp)) hQ.1 (hEvalAeval _ (by simp)) hSubfield_7 hw,
      (evalEqZero_5 P₄ c₄ t y (hEvalAeval t (by simp)) (hEvalAeval y (by simp))).2, hQ.2]
  have ht' : Transcendental F t' :=
    transcendentalInProof_25 (spec wittVector_4 G) (spec wittVector_4 P₃) (spec wittVector_4 Q₃) (specNeZero wittVector_4 _ hlt) hOneLeMul_4 (hsvImpl ▸ hIsUnitEqMapNeZeroIff)
  let φ₀ : F⟮t₁⟯ →+* AlgebraicClosure K :=
    (algebraMap F⟮t'⟯ (AlgebraicClosure K)).comp (adjoinInProof_2 hmodImpl.transcendental ht' : F⟮t₁⟯ →+* F⟮t'⟯)
  have hφ₀ : φ₀.comp (aevalAdjoinSimple_3 t₁) = (aeval t' : F[X] →ₐ[F] AlgebraicClosure K).toRingHom :=
    RingHom.ext fun p => by
      simp only [RingHom.comp_apply, φ₀, RingHom.coe_coe, adjoinIdentity_21]
      exact aevalIdentity_203 t' p
  have hz₀ : (minpoly F⟮t₁⟯ y₁).eval₂ φ₀ y'' = 0 := minpolyEqZero hmodImpl φ₀ y'' (by rw [eval₂_map, hφ₀]; exact hOneLeMul_4)
  set σ := castSuccEqLast hmodImpl φ₀ y'' hz₀
  have hIntermediateFieldIdentity_2 : ∀ c : F, σ (algebraMap F K c) = algebraMap F (AlgebraicClosure K) c := fun c => by
    rw [IsScalarTower.algebraMap_apply F F⟮t₁⟯ K, algebraMapIdentity_70]
    simp [φ₀]
  have onePoint_32 : σ t₁ = t' := by
    have h1 : t₁ = algebraMap F⟮t₁⟯ K (aevalAdjoinSimple_3 t₁ X) := by simp [aevalAdjoinSimple_3]
    rw [h1, algebraMapIdentity_70, ← RingHom.comp_apply, hφ₀]
    simp
  have powersInProof : σ y₁ = y'' := xIdentity_72 hmodImpl φ₀ y'' hz₀
  have sizedInProof_31 : σ s₁ = ι s₁ := by
    rw [hsvImpl, hSpecIdentity_2, map_div₀, map_eval₂ σ hIntermediateFieldIdentity_2, map_eval₂ σ hIntermediateFieldIdentity_2, onePoint_32, powersInProof]
  have algebraMapInProof_169 : σ w₁ = w' := by
    rw [hwv, hSpecIdentity_5, map_div₀, map_eval₂ σ hIntermediateFieldIdentity_2, map_eval₂ σ hIntermediateFieldIdentity_2, onePoint_32, powersInProof]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.derivative_map, eval_map, ← specEqDerivative wittVector_4 G' computableInProof_144, ← hAlgebraicClosurePush, ← hAlgebraicClosurePush_2,
      ← (evalEqZero_5 (derivative G') continuousGtFderiv s w (hEvalAeval s (by simp)) (hEvalAeval w (by simp))).2]
    have h := evalEqZero_5 (derivative G') continuousGtFderiv s w (hEvalAeval s (by simp)) (hEvalAeval w (by simp))
    exact valuationNeZero z' h.1 (hEvalAeval _ (by simp)) hd
  · have hcomp : ι.comp (algebraMap F⟮s₁⟯ K) = σ.comp (algebraMap F⟮s₁⟯ K) :=
      RingHom.ext fun c => (memAdjoinSimpleIffMapDivEq σ ι hIntermediateFieldIdentity_2 hAlgebraMapIdentity_50 sizedInProof_31 c.2).symm
    rw [IsRoot, eval_map, hcomp, ← algebraMapInProof_169, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

end Corollaries.Curves
