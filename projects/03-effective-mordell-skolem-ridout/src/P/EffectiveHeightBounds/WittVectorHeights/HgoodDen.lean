module
public import P.EffectiveHeightBounds.WittVectorHeights.Omega
import P.EffectiveHeightBounds.WittVectorHeights.Polynomial

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial depthInProof HomogeneousBasisOfLinearTheory

section Class

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L']

theorem gMembership_30 {G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hG : G ∈ 𝒞.mvPolynomialInProof_167) : G ∈ 𝒞.I := by
  have h := Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h]
  exact Submodule.subset_span hG

omit [NumberField L] [NumberField L'] in
theorem algebraMapIdentity_469 (Dc : PadicValNatData 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    Dc.valuationIdentity_4 t y = fun v =>
      algebraMap L L' Dc.s ^ Sum.elim (fun _ => 1) 𝒞.wt v * 𝒞.elimAlgebraMap t y v := by
  funext v
  rcases v with a | j <;> simp [PadicValNatData.valuationIdentity_4, Cone.aevalIdentityLaurentPolynomial, Cone.elimAlgebraMap]

omit [NumberField L] [NumberField L'] in
theorem algebraMapIdentity_622 (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (t : 𝒞.θ → L) (y : 𝒞.η → L') (hs : D.s ≠ 0)
    (v : 𝒞.θ ⊕ 𝒞.η) :
    subringMvPowerSeries.valuationIdentity_4 t y v = algebraMap L L' (subringMvPowerSeries.s / D.s) ^ 𝒞.expBound v * D.valuationIdentity_4 t y v := by
  have hs' : algebraMap L L' D.s ≠ 0 := (map_ne_zero _).mpr hs
  rcases v with a | j <;> simp [PadicValNatData.valuationIdentity_4, Cone.aevalIdentityLaurentPolynomial, Cone.expBound, div_pow] <;>
    field_simp

theorem polynomialNeZero_2 {K : Type} [Field K] [NumberField K] (θ : K) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ)) ≠ 0 := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)

variable (ζ : depthInProof 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (c : Bool) (Dc : PadicValNatData 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

theorem algebraMapIdentity_581 (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) :
    polynomialInProof_58 ζ Dc.padicValNatInProof (polynomialMvPolynomial_15 c) = algebraMap L L' Dc.polynomialMvPolynomial :=
  polynomialIdentity_72 ζ _ _ _ _ _ (fun k => by
    rw [towerConstantsEqDen, denIdentity_8 ζ (c := c) (l := inlInr_36 c k)
      (by simp [inlInr_7, inlInr_36])]) hd.2.2.2.1

theorem polynomialEqValuationIdentity (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) (v : 𝒞.θ ⊕ 𝒞.η) :
    polynomialInProof_58 ζ Dc.padicValNatInProof (frameInProof_15 c v) = Dc.valuationIdentity_4 t y v := by
  rcases v with a | j
  · exact polynomialEqAlgebraMap_3 ζ c _ _ _ _ _ _ (algebraMapIdentity_581 ζ c Dc hd) (fun k => by
      rw [towerConstantsEqDen, denIdentity_8 ζ (c := c) (l := inlInr_35 c a k)
        (by simp [inlInr_7, inlInr_35])]) (hd.2.2.2.2.1 a)
  · exact polynomialIdentity_72 ζ _ _ _ _ _ (fun k => by
      rw [towerConstantsEqDen, denIdentity_8 ζ (c := c) (l := inlInr_29 c j k)
        (by simp [inlInr_7, inlInr_29])]) (hd.2.2.2.2.2.1 j)

theorem polynomialIdentity_128 (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) :
    polynomialInProof_58 ζ Dc.padicValNatInProof (polynomialMvPolynomial_27 c) = Dc.G :=
  polynomialIdentity_72 ζ _ _ _ _ _ (fun k => by
    rw [towerConstantsEqDen, denIdentity_8 ζ (c := c) (l := inlInr_27 c k)
      (by simp [inlInr_7, inlInr_27])]) hd.2.2.2.2.2.2.1

theorem polynomialIdentity_181 (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) (f : 𝒞.Φ) :
    polynomialInProof_58 ζ Dc.padicValNatInProof (polynomialMvPolynomial_20 c f) = Dc.A f :=
  polynomialIdentity_72 ζ _ _ _ _ _ (fun k => by
    rw [towerConstantsEqDen, denIdentity_8 ζ (c := c) (l := inlInr_48 c f k)
      (by simp [inlInr_7, inlInr_48])]) (hd.2.2.2.2.2.2.2 f)

theorem towerConstantsEqZero (θ : L')
    (hminImpl : minpoly ℚ θ = polynomialInProof_10 _ (ζ (den c)) (fun k => ζ (inlInr_22 c k)))
    (h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ (Module.finrank ℚ L'))) (hh : polynomialInProof_58 ζ θ h = 0)
    (k : Fin (Module.finrank ℚ L')) : towerConstants_3 ζ (mvPolynomialInProof_132 c h k) = 0 := by
  rw [mvPolynomialInProof_132, coeffIdentity_175 _ (monicPolynomial c), towerConstantsEqMinpoly ζ c θ hminImpl]
  exact coeffEqZero_31 _ _ hh _

theorem finrankEqNorm_2 (θ : L') (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hminImpl : minpoly ℚ θ = polynomialInProof_10 _ (ζ (den c)) (fun k => ζ (inlInr_22 c k)))
    (h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ (Module.finrank ℚ L'))) :
    towerConstants_3 ζ (matrixDet_4 (polynomialMvPolynomial_9 c) (Module.finrank ℚ L') h) =
      Algebra.norm ℚ (polynomialInProof_58 ζ θ h) := by
  rw [matrixDetIdentity _ (monicPolynomial c), towerConstantsEqMinpoly ζ c θ hminImpl, matrixDetEqNorm hθ]
  rfl

theorem polynomialEqAlgebraMap_14 (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) :
    polynomialInProof_58 ζ Dc.padicValNatInProof ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp (polynomialMvPolynomial_15 c)) =
      algebraMap L L' (Polynomial.aeval Dc.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ Dc.polynomialMvPolynomial))) := by
  rw [polynomialIdentity_98, algebraMapIdentity_581 ζ c Dc hd, ← Polynomial.derivative_map,
    towerConstantsEqMinpoly_2 ζ c Dc.polynomialMvPolynomial hd.2.2.1, Polynomial.aeval_algebraMap_apply]

theorem valueEqZero_872 (g : ℕ) (hvImpl : Dc.IntermediateFieldAdjoinCondition_7 g t y) (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0)
    (i : mvPolynomialInProof_369 𝒞 (Module.finrank ℚ L')) :
    towerConstants_3 ζ (mvPolynomialInProof_98 g c i) = 0 := by
  have hptImpl := polynomialEqValuationIdentity ζ c Dc hd
  rcases i with k | ⟨G, k⟩ | k
  · refine towerConstantsEqZero ζ c Dc.padicValNatInProof hd.2.1 _ ?_ k
    rw [polynomialIdentity_98, algebraMapIdentity_581 ζ c Dc hd, towerConstantsEqMinpoly_2 ζ c Dc.polynomialMvPolynomial hd.2.2.1,
      Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  · refine towerConstantsEqZero ζ c Dc.padicValNatInProof hd.2.1 _ ?_ k
    rw [polynomialEqAeval_9]
    simp only [hptImpl]
    rw [algebraMapIdentity_469]
    exact aevalEqZero_74 _ _ _ 𝒞.I 𝒞.submoduleIdentity hI G.1 (gMembership_30 G.2)
  · refine towerConstantsEqZero ζ c Dc.padicValNatInProof hd.2.1 _ ?_ k
    simp only [map_sub, map_sum, map_mul, map_pow, polynomialEqAeval_9, hptImpl,
      polynomialIdentity_128 ζ c Dc hd, polynomialIdentity_181 ζ c Dc hd]
    rw [hvImpl.2.2.2.2, sub_self]

theorem mapPowMapMulEq (g a : ℕ) (hvImpl : Dc.IntermediateFieldAdjoinCondition_7 g t y) (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) :
    towerConstants_3 ζ (mvPolynomialInProof_298 g a c) = Dc.normAlgebraMap_2 g a := by
  rw [mvPolynomialInProof_298, finrankEqNorm_2 ζ c Dc.padicValNatInProof hvImpl.1 hd.2.1, PadicValNatData.normAlgebraMap_2, map_pow,
    map_pow, map_mul, polynomialEqAlgebraMap_14 ζ c Dc hd, polynomialIdentity_128 ζ c Dc hd]

theorem finrankDistinct (g : ℕ) (hvImpl : Dc.IntermediateFieldAdjoinCondition_7 g t y) (hd : Dc.DenMinpolyCondition d₀ _ c t y ζ) :
    towerConstants_3 ζ (matrixDet_4 (polynomialMvPolynomial_9 c) (Module.finrank ℚ L')
      (Polynomial.derivative (polynomialMvPolynomial_9 c))) ≠ 0 ∧
    towerConstants_3 ζ (matrixDet_4 (polynomialMvPolynomial_9 c) (Module.finrank ℚ L')
      ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp (polynomialMvPolynomial_15 c))) ≠ 0 ∧
    towerConstants_3 ζ (matrixDet_4 (polynomialMvPolynomial_9 c) (Module.finrank ℚ L') (polynomialMvPolynomial_27 c)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [finrankEqNorm_2 ζ c Dc.padicValNatInProof hvImpl.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff]
  · rw [polynomialIdentity_92, ← Polynomial.derivative_map, towerConstantsEqMinpoly ζ c Dc.padicValNatInProof hd.2.1]
    exact polynomialNeZero_2 _
  · rw [polynomialEqAlgebraMap_14 ζ c Dc hd]
    exact (map_ne_zero _).mpr (polynomialNeZero_2 _)
  · rw [polynomialIdentity_128 ζ c Dc hd]
    exact hvImpl.2.2.2.1

end Class

section Final

variable {𝒞 : Cone} {d₀ : ℕ} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
  [Algebra L L'] (ζ : depthInProof 𝒞 d₀ (Module.finrank ℚ L') → ℤ) (D subringMvPowerSeries : PadicValNatData 𝒞 L L')
  {t : 𝒞.θ → L} {y : 𝒞.η → L'}

omit [NumberField L] [Algebra L L'] in
theorem polynomialIdentity_193 (hx : InrInlCondition_5 d₀ _ D subringMvPowerSeries ζ) :
    polynomialInProof_58 ζ D.padicValNatInProof polynomialMvPolynomial_38 = subringMvPowerSeries.padicValNatInProof :=
  polynomialIdentity_72 ζ _ _ _ _ _ (fun k => by
    rw [towerConstantsEqDen, denIdentity_13 ζ (l := inrInl_26 k)
      (by simp [inrInl_4, inrInl_26])])
    hx.2.1

omit [NumberField L] [Algebra L L'] in
theorem polynomialIdentity_160 (hx : InrInlCondition_5 d₀ _ D subringMvPowerSeries ζ) :
    polynomialInProof_58 ζ subringMvPowerSeries.padicValNatInProof polynomialMvPolynomial_42 = D.padicValNatInProof :=
  polynomialIdentity_72 ζ _ _ _ _ _ (fun k => by
    rw [towerConstantsEqDen, denIdentity_13 ζ (l := inrInl_31 k)
      (by simp [inrInl_4, inrInl_31])]) hx.2.2.1

theorem algebraMapIdentity_360 (hd : D.DenMinpolyCondition d₀ _ true t y ζ)
    (hx : InrInlCondition_5 d₀ _ D subringMvPowerSeries ζ) :
    polynomialInProof_58 ζ D.padicValNatInProof polynomialMvPolynomial_39 = algebraMap L L' (subringMvPowerSeries.s / D.s) :=
  polynomialEqAlgebraMap_3 ζ true _ _ _ _ _ _ (algebraMapIdentity_581 ζ true D hd) (fun k => by
    rw [towerConstantsEqDen, denIdentity_13 ζ (l := inrInl_32 k)
      (by simp [inrInl_4, inrInl_32])])
    hx.2.2.2

theorem normIdentity_90 (g : ℕ) (hvImpl : D.IntermediateFieldAdjoinCondition_7 g t y) (hd : D.DenMinpolyCondition d₀ _ true t y ζ)
    (hx : InrInlCondition_5 d₀ _ D subringMvPowerSeries ζ) :
    towerConstants_3 ζ mvPolynomialInProof_258 = Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) := by
  rw [mvPolynomialInProof_258, finrankEqNorm_2 ζ true D.padicValNatInProof hvImpl.1 hd.2.1,
    algebraMapIdentity_360 ζ D subringMvPowerSeries hd hx]

theorem valueEqZero_1202 (g : ℕ) (hvImpl : D.IntermediateFieldAdjoinCondition_7 g t y) (hd : D.DenMinpolyCondition d₀ _ true t y ζ)
    (hdSImpl : subringMvPowerSeries.DenMinpolyCondition d₀ _ false t y ζ) (hx : InrInlCondition_5 d₀ _ D subringMvPowerSeries ζ)
    (i : depthInProof_11 𝒞 (Module.finrank ℚ L')) : towerConstants_3 ζ (mvPolynomialInProof_236 i) = 0 := by
  rcases i with k | k | ⟨v, k⟩
  · refine towerConstantsEqZero ζ true D.padicValNatInProof hd.2.1 _ ?_ k
    rw [polynomialIdentity_98, polynomialIdentity_193 ζ D subringMvPowerSeries hx, towerConstantsEqMinpoly ζ false subringMvPowerSeries.padicValNatInProof hdSImpl.2.1,
      minpoly.aeval]
  · refine towerConstantsEqZero ζ true D.padicValNatInProof hd.2.1 _ ?_ k
    rw [map_sub, polynomialIdentity_98, polynomialIdentity_193 ζ D subringMvPowerSeries hx, polynomialIdentity_75, ← polynomialIdentity_92,
      polynomialIdentity_160 ζ D subringMvPowerSeries hx, sub_self]
  · refine towerConstantsEqZero ζ true D.padicValNatInProof hd.2.1 _ ?_ k
    rw [map_sub, map_mul, map_pow, polynomialIdentity_98, polynomialIdentity_193 ζ D subringMvPowerSeries hx,
      ← polynomialIdentity_92, polynomialEqValuationIdentity ζ false subringMvPowerSeries hdSImpl, algebraMapIdentity_360 ζ D subringMvPowerSeries hd hx,
      polynomialEqValuationIdentity ζ true D hd, algebraMapIdentity_622 D subringMvPowerSeries t y hvImpl.2.2.1, sub_self]

end Final

public theorem hgoodDen : ConeNumberFieldCondition_7 := by
  intro 𝒞 g e d a a' K a₀ α L L' _ _ _ _ _ t y D subringMvPowerSeries S ζ hgood hD hDS hd hdSImpl hx hOverBound
  have h₁ : ζ (den true) ≠ 0 := hd.1.ne'
  have h₂ : ζ (den false) ≠ 0 := hdSImpl.1.ne'
  have h₃ : ζ inrInl_3 ≠ 0 := hx.1.ne'
  have hclear : ∀ E, towerConstants_3 ζ E = 0 → eval ζ (mvPolynomialInProof_59 E) = 0 := fun E hE => by
    obtain ⟨u, -, he⟩ := uNeEval ζ h₁ h₂ h₃ E
    have : ((eval ζ (mvPolynomialInProof_59 E) : ℤ) : ℚ) = 0 := by rw [he]; exact mul_eq_zero_of_right _ hE
    exact_mod_cast this
  have hEvalDistinct_13 : ∀ E, towerConstants_3 ζ E ≠ 0 → eval ζ (mvPolynomialInProof_59 E) ≠ 0 := fun E hE h0 => by
    obtain ⟨u, hu, he⟩ := uNeEval ζ h₁ h₂ h₃ E
    rw [h0, Int.cast_zero] at he
    exact mul_ne_zero hu hE he.symm
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with ⟨c, i⟩ | i | i
    · cases c
      · exact hclear _ (valueEqZero_872 ζ false subringMvPowerSeries g hDS hdSImpl hgood.2.2.1 i)
      · exact hclear _ (valueEqZero_872 ζ true D g hD hd hgood.2.2.1 i)
    · exact hclear _ (valueEqZero_1202 ζ D subringMvPowerSeries g hD hd hdSImpl hx i)
    · obtain ⟨hB, -, hX, -, hA, hrootsInProof_8, -, -⟩ := hOverBound
      fin_cases i
      · have hnum : towerConstants_3 ζ (mvPolynomialInProof_250 g e a a') = (ζ (den true) : ℚ) ^ a' *
            D.normAlgebraMap_2 g a * Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) ^
              (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat := by
          simp only [mvPolynomialInProof_250, map_mul, map_pow, towerConstantsEqDen, denIdentity_6,
            mapPowMapMulEq ζ true D g a hD hd, normIdentity_90 ζ D subringMvPowerSeries g hD hd hx]
        have hden : towerConstants_3 ζ (mvPolynomialInProof_240 g e a a') = (ζ (den false) : ℚ) ^ a' *
            subringMvPowerSeries.normAlgebraMap_2 g a * Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) ^
              (depthInProof_4 (𝒞 := 𝒞) g e a).toNat := by
          simp only [mvPolynomialInProof_240, map_mul, map_pow, towerConstantsEqDen, denIdentity_6,
            mapPowMapMulEq ζ false subringMvPowerSeries g a hDS hdSImpl, normIdentity_90 ζ D subringMvPowerSeries g hD hd hx]
        have hden0Impl : towerConstants_3 ζ (mvPolynomialInProof_240 g e a a') ≠ 0 := by
          rw [hden]
          refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h₂)) ?_)
            (pow_ne_zero _ ?_)
          · rw [PadicValNatData.normAlgebraMap_2]
            exact pow_ne_zero _ (by
              rw [Ne, Algebra.norm_eq_zero_iff]
              exact mul_ne_zero ((map_ne_zero _).mpr (polynomialNeZero_2 _))
                hDS.2.2.2.1)
          · rw [Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
            exact div_ne_zero hDS.2.2.1 hD.2.2.1
        have infinitePlaceInProof_41 : (ζ (surjectiveIffValuation 0) : ℚ) / ζ (surjectiveIffValuation 1) =
            towerConstants_3 ζ (mvPolynomialInProof_250 g e a a') / towerConstants_3 ζ (mvPolynomialInProof_240 g e a a') := by
          rw [hX, hnum, hden, normAlgebraMap]
        have hB' : (ζ (surjectiveIffValuation 1) : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
        rw [div_eq_div_iff hB' hden0Impl] at infinitePlaceInProof_41
        have key : ∀ A B k x z : ℚ, A * x = z * B → A * (k * x) - B * (k * z) = 0 :=
          fun A B k x z h => by linear_combination k * h
        have : ((eval ζ (mvPolynomialInProof_149 g e a a' 0) : ℤ) : ℚ) = 0 := by
          simp only [mvPolynomialInProof_149, map_sub, map_mul, eval_X, Int.cast_sub, Int.cast_mul]
          rw [evalEqDen ζ h₁ h₂ h₃, evalEqDen ζ h₁ h₂ h₃,
            max_comm (supportSup_5 (inlInr_7 true) (mvPolynomialInProof_250 g e a a')),
            max_comm (supportSup_5 (inlInr_7 false) (mvPolynomialInProof_250 g e a a')),
            max_comm (supportSup_5 inrInl_4 (mvPolynomialInProof_250 g e a a'))]
          exact key _ _ _ _ _ infinitePlaceInProof_41
        exact_mod_cast this
      · change eval ζ (mvPolynomialInProof_149 g e a a' 1) = 0
        simp only [mvPolynomialInProof_149, map_sub, map_mul, eval_X, hA, sub_self]
      · change eval ζ (mvPolynomialInProof_149 g e a a' 2) = 0
        simp only [mvPolynomialInProof_149, map_sub, map_add, map_mul, eval_X, map_one, hrootsInProof_8, sub_self]
  · have hT := finrankDistinct ζ true D g hD hd
    have hF := finrankDistinct ζ false subringMvPowerSeries g hDS hdSImpl
    have hOneStrictBound_4 : towerConstants_3 ζ (matrixDet_4 (polynomialMvPolynomial_9 true) (Module.finrank ℚ L')
        (frameInProof_15 true (Sum.inl a₀))) ≠ 0 := by
      rw [finrankEqNorm_2 ζ true D.padicValNatInProof hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        polynomialEqValuationIdentity ζ true D hd]
      exact (map_ne_zero _).mpr (mul_ne_zero hD.2.2.1 hgood.2.2.2.2.1)
    have hΔ : towerConstants_3 ζ (matrixDet_4 (polynomialMvPolynomial_9 true) (Module.finrank ℚ L')
        (aeval (frameInProof_15 true) (𝒞.Δ α))) ≠ 0 := by
      rw [finrankEqNorm_2 ζ true D.padicValNatInProof hD.1 hd.2.1, Ne, Algebra.norm_eq_zero_iff,
        polynomialEqAeval_9]
      simp only [polynomialEqValuationIdentity ζ true D hd]
      rw [algebraMapIdentity_469]
      obtain ⟨m, hm⟩ := 𝒞.hIsWeightedHomogeneousGt_2 α
      rw [aevalIdentity_218 _ _ _ _ hm]
      exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hD.2.2.1)) hgood.2.2.2.1
    have hR : towerConstants_3 ζ mvPolynomialInProof_258 ≠ 0 := by
      rw [normIdentity_90 ζ D subringMvPowerSeries g hD hd hx, Ne, Algebra.norm_eq_zero_iff, map_eq_zero]
      exact div_ne_zero hDS.2.2.1 hD.2.2.1
    simp only [mvPolynomialInProof_94, map_mul, Fintype.prod_bool, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (hEvalDistinct_13 _ hT.1) (hEvalDistinct_13 _ hT.2.1)) (hEvalDistinct_13 _ hT.2.2))
        (mul_ne_zero (mul_ne_zero (hEvalDistinct_13 _ hF.1) (hEvalDistinct_13 _ hF.2.1)) (hEvalDistinct_13 _ hF.2.2))))
      (hEvalDistinct_13 _ hOneStrictBound_4)) (hEvalDistinct_13 _ hΔ)) (hEvalDistinct_13 _ hR)

end Arithmetic.AbelianHeights
