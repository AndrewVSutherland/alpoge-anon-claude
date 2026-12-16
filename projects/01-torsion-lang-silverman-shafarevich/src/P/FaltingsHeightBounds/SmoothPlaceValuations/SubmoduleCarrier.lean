module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GoodReduction.HcompHchart
public import P.FaltingsHeightBounds.GoodReduction.FractionalIdeal
public import P.FaltingsHeightBounds.GoodReduction.HindepHspan2
public import P.FaltingsHeightBounds.SmoothPlaceValuations.Submodule2

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron ArithmeticAbelianHeightsCondition_12 Module
open scoped nonZeroDivisors

public theorem submoduleCarrier_3 : ArithmeticAbelianHeightsCondition_364 := by
  rintro K₀ g L K _ _ _ _ m _ H hasImpl ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers L (𝓞 L) (m.algebraMapCoeff L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact NumberFieldTopFormModelCondition_2.regularOn_3 _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact NumberFieldTopFormModelCondition_2.regularOn_2 (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact NumberFieldTopFormModelCondition_2.regularOn (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.dualInProof_8 L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.dualInProof_34 g L K m I 1 I₀ one_pos hasImpl ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* AlgebraicClosureCarrier) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] AlgebraicClosureCarrier)⟩
    obtain ⟨s, hs'⟩ := (K₀.dualInProof_11 L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.dualInProof_11 L (a'.comp j)).2.1 s
    obtain ⟨O, smImpl, differentiableOnIdentity, comapIdentity_2⟩ := pushNegFractionalIdeal L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := haveIEssFiniteType_2 L K g w O _ m.isTranscendenceBasis smImpl differentiableOnIdentity
    obtain ⟨O', hT', up⟩ := hindepHspan L K g w O T hT L' K' w' hb (TopFormModelCoeffCondition_3.isAbovePlace rfl hs hs')
    obtain ⟨f, hf⟩ := TopFormModelCoeffCondition_3.derivationEqAlgebraMap K₀.dualInProof_6 hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (TopFormModelCoeffCondition_3.eIdentity_8 K₀.dualInProof_6 basis.1
      (hf.trans (by simp [q, natDegreeIdentity]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := haveIEssFiniteType L K w O smImpl differentiableOnIdentity f f₀
    have ord := comapIdentity_2 e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.algebraMapCoeff L K = _ from hf, Fin.sum_univ_one, natDegreeIdentity, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, primrecSucc⟩ := FractionalIdealSmoothMultipliers.cNePlaceOrder w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (differentiableOnIdentity _).2 ((valuationIffNumberField w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [placeOrderIdentity_2] at ord ⊢; rw [placeOrderIdentity w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := TopFormModelCoeffCondition_3.eMemO K₀.dualInProof_6 hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.algebraMapCoeff L' K' = _ from TopFormModelCoeffCondition_3.algebraMapIdentity_11 K₀.dualInProof_13 j (algebraMap K K') hj.symm hf, natDegreeIdentity,
        smul_smul] at this)
    refine ⟨d, sub hd, ?_⟩
    rw [pow_one, ← div_le_one₀ (zero_lt_iff.2 (by simpa using d₀)), ← map_div₀, ← hT'.above]
    convert O'.mul_mem reg (up _ (O.mul_mem int h₂)) using 1
    have q : f * (algebraMap L K (d * e)⁻¹ * (algebraMap L K e / f)) = (algebraMap L K d)⁻¹ := by
      have : algebraMap L K e ≠ 0 := by simpa using e₀
      rw [map_inv₀, map_mul]
      field_simp
    rw [mul_assoc, ← map_mul, q, map_div₀, show algebraMap L' K' (j d) = _ from RingHom.congr_fun hj d, div_eq_mul_inv,
      RingHom.comp_apply, map_inv₀]⟩
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => (h L' K' b hb).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩⟩
  rwa [Nat.cast_one, div_one, neg_div, add_div]

end Arithmetic.AbelianHeights.SmoothPlaces
