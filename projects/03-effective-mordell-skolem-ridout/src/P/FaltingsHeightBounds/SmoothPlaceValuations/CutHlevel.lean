module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ComapApplyMemFieldRange

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron SubalgebraValuationCondition_2

public theorem cutHlevel : ArithmeticAbelianHeightsCondition_309 := by
  intro K₀ L K F _ _ _ _ _ _ a ψ hclImpl g s w O T v hMulMemAdjoin hch hbas hvc cut
  classical
  have elimInrSubfield : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, hupImpl⟩ := K₀.logBound_18 L K F a ψ hclImpl
  have hlevel : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : AlgebraicClosureCarrier), (S : Set F) ⊆ K₁ ∧
      algebraMap AlgebraicClosureCarrier F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → KaehlerDifferentialCondition_2 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* AlgebraicClosureCarrier := algebraMap L₁ AlgebraicClosureCarrier
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, hallImpl⟩ := hupImpl L₁ b a' hab
    obtain ⟨ψ', hcl', hHclHrange, hrange⟩ := hallImpl K' hK'
    obtain ⟨w', hw'⟩ := valuationLtOne_12 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have isAbovePlace_4 : IsAbovePlace w w' := isAbovePlace hab hMulMemAdjoin hw'
    have hValueEqZero_23 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, hHclHrange]
    have algebraMapInProof_161 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, hcl'.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, hAevalEqAlgebraMap_3, hValuationIdentity⟩ := NumberFieldHeightOneSpectrum_19.hcompNeron L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' isAbovePlace_4
      (fun x => by rw [Valuation.comap_apply, hValueEqZero_23]; exact elimInrSubfield x)
      (fun c => by rw [Valuation.comap_apply, algebraMapInProof_161]; exact hw' c)
    rw [Valuation.comap_apply, algebraMapInProof_161] at hr1
    simp only [Valuation.comap_apply, algebraMapInProof_161] at hAevalEqAlgebraMap_3
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := hAevalEqAlgebraMap_3 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [algebraMapInProof_161, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | hn0Impl
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n hn0Impl] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ KaehlerDifferentialCondition_2 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, hHclHrange]
        exact ⟨(elimInrSubfield o).2 ho, spanLetI hclImpl hch (fun z hz => (elimInrSubfield z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, hcl'.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), algebraMapInProof_54 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have isAlgebraicInProof_152 : Set.range a' = (L₁ : Set AlgebraicClosureCarrier) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, isAlgebraicInProof_152]
      exact hS
    · rw [← RingHom.comp_apply, hcl'.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact hAevalEqAlgebraMap_3 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, hytImpl⟩ := hValuationIdentity y hx1
      simp only [Valuation.comap_apply] at hvt
      have ht0Impl : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have hdivImpl : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← hytImpl, map_mul, mul_inv_cancel_right₀ ht0Impl]
      rw [hdivImpl]
      exact (hA z hz).2.mul ((hA t ht).2.fderivIdentity hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.dualInProof_15 L K F a ψ hclImpl g 1 T).1).1 hbas, fun i => (elimInrSubfield _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, hValueNeZero, primrecSuccPolynomial, hAevalEqAlgebraMap_3, -⟩ := hlevel S
    exact ⟨K₁, π, hS, hπ, hValueNeZero, primrecSuccPolynomial, hAevalEqAlgebraMap_3⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := hlevel {f}
    exact hfr f (hS (by simp)) hf

end Arithmetic.AbelianHeights.SmoothPlaces
