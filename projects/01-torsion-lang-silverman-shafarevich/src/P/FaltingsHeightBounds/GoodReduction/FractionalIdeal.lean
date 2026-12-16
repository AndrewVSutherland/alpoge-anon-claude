module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GoodReduction.PushNegFractionalIdeal
public import P.FaltingsHeightBounds.GoodReduction.HaveIEssFiniteType2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace FractionalIdealSmoothMultipliers
open NumberField IsDedekindDomain FractionalIdeal Neron Neron.ArithmeticAbelianHeightsCondition_12

theorem isTranscendenceBasisInProof_2 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : BijectiveOfRealCondition L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem unfoldNegSmulEq {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    natDegreeIdentity L (-φ) x = -natDegreeIdentity L φ x := by
  unfold natDegreeIdentity
  exact neg_smul _ _

theorem cNePlaceOrder {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ placeOrder w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have hPolynomialGtAlgebraMap : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have hIWImpl : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have hNeInProof : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI hPolynomialGtAlgebraMap, count_self] at this
    omega
  obtain ⟨c, hCIdentity_3, hExistsOfLtLtOfLeOfNe_2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIWImpl hNeInProof)
  have hc0 : c ≠ 0 := fun h => hExistsOfLtLtOfLeOfNe_2 (h ▸ zero_mem _)
  refine ⟨c, hCIdentity_3, hc0, not_lt.1 fun hlt => hExistsOfLtLtOfLeOfNe_2 ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 hCIdentity_3)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, hJImpl⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have hJne : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [hJImpl]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have hJ0Impl : J ≠ 0 := fun h => hJne (by rw [h]; simp)
  have hcountImpl : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = placeOrder w c - count L w I := by
    rw [hJImpl, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), countEqPlaceOrder w hc0,
      count_inv]
    ring
  rw [count_coe L w hJ0Impl] at hcountImpl
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd hJ0Impl w.irreducible).1 (by omega)
  have hspImpl : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [hJImpl, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, hspImpl, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end FractionalIdealSmoothMultipliers

open FractionalIdealSmoothMultipliers NumberField IsDedekindDomain FractionalIdeal Neron Neron.ArithmeticAbelianHeightsCondition_12 in
public theorem fractionalIdeal_3 : ArithmeticAbelianHeightsCondition_264 := by
  intro distCone hFLeM_2 hSLImpl hPU L K F _ _ _ _ _ _ a ψ hclImpl g φ x I hx hI0 fractionalIdeal_6 s
  classical
  obtain ⟨w, hw⟩ := (hSLImpl L a).2.1 s
  obtain ⟨O, hFractionalIdeal_17, hFractionalIdeal_11, regularOnAlgebraMap_2⟩ := pushNegFractionalIdeal L K g (natDegreeIdentity L φ x) I hI0 fractionalIdeal_6 w
  obtain ⟨T, hT⟩ := haveIEssFiniteType_2 L K g w O x (isTranscendenceBasisInProof_2 hx) hFractionalIdeal_17 hFractionalIdeal_11
  have hTB : BijectiveOfRealCondition L T := ((distCone L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, mvPolynomialInProof_37, hFInProof_2, elimInrSubfield⟩ := hPU L K F a ψ hclImpl g s w O T hw hT hTB
  obtain ⟨f₀, hf₀, -⟩ := ((distCone L K g T).2.2 hTB).1 (natDegreeIdentity L φ x)
  have hform : natDegreeIdentity AlgebraicClosureCarrier (ψ φ) (ψ ∘ x) = natDegreeIdentity AlgebraicClosureCarrier (ψ f₀) (ψ ∘ T) := by
    have h := (hFLeM_2 L K AlgebraicClosureCarrier F a ψ g 2 ![φ, -f₀] ![x, T] hclImpl.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, unfoldNegSmulEq, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [unfoldNegSmulEq, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ valuationInProof_3 s (ψ φ) (ψ ∘ x) := by
    unfold valuationInProof_3
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨mvPolynomialInProof_37, ψ ∘ T, ψ f₀, hFInProof_2, hform, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), hclImpl.1, RingHom.comp_apply, mvPolynomialInProof_37.const]
  obtain ⟨c₁, hFractionalIdeal_10, hValueNonneg_66, hc₁⟩ := cNePlaceOrder w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have inlInr := idealNeZero_2 w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero hValueNonneg_66 (inv_ne_zero inlInr)
    have hreg : RegularOn L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • natDegreeIdentity L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [natDegreeIdentity]
    have h := regularOnAlgebraMap_2 _ hc0 hreg
    rw [placeOrderIdentity w hValueNonneg_66 (inv_ne_zero inlInr), placeOrderIdentity_2] at h
    have := placeOrderPos w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := haveIEssFiniteType L K w O hFractionalIdeal_17 hFractionalIdeal_11 f₀ hf
  have hreg : RegularOn L O (algebraMap L K e⁻¹ • natDegreeIdentity L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, natDegreeIdentity, smul_smul]
  have hle := regularOnAlgebraMap_2 e⁻¹ (inv_ne_zero he0) hreg
  rw [placeOrderIdentity_2] at hle
  refine ⟨c₁, hFractionalIdeal_10, ?_⟩
  have hCeNonneg : c₁ * e ≠ 0 := mul_ne_zero hValueNonneg_66 he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (hFractionalIdeal_11 _).2 ((valuationIffNumberField w (inv_ne_zero hCeNonneg)).2
    (by rw [placeOrderIdentity_2, placeOrderIdentity w hValueNonneg_66 he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hValueNonneg_66
  have heImpl : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have hAlgebraMapEqValuationLeOneIff : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (elimInrSubfield _).1 hAlgebraMapEqValuationLeOneIff
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * valuationInProof_3 s (ψ φ) (ψ ∘ x) := by gcongr

end Arithmetic.AbelianHeights.Dual
