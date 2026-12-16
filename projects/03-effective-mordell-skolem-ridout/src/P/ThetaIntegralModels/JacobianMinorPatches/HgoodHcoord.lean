module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

private theorem mulIdentity_638 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((valInvSubtype B hy o a * (valInvSubtype B hy o c)⁻¹ : (submoduleLeSum B y)ˣ) : submoduleLeSum B y)) : K) =
      y a / y c := by
  simp [valInvSubtype, div_mul_div_cancel₀ (hy o)]

theorem hgoodHcoord : ArithmeticAbelianHeightsCondition_374 := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π hgood
  obtain ⟨hinj, -, hcoord, hvan, -⟩ := hgood
  have hy := F.valueNeZero_16
  have : Nonempty F.carrierInProof_3 := ⟨F.origin⟩
  obtain ⟨hchart, hadj, hsmImpl⟩ := hc B K F.carrierInProof_3 F.coord hy F.origin
  obtain ⟨e, he, hspanImpl⟩ := hb B K F.carrierInProof_3 F.carrierInProof_4 g F.coord π.denCoord π.base hy
    π.isUnitDenCoord (hf B K F.carrierInProof_3 F.carrierInProof_4 g F.coord π.denCoord F.origin hy
      (π.faithful F.origin))
  have hrepr : ∀ c a b, e.repr (KaehlerDifferential.D B (submoduleLeSum B F.coord)
      ((valInvSubtype B hy F.origin a * (valInvSubtype B hy F.origin c)⁻¹ : (submoduleLeSum B F.coord)ˣ) :
        submoduleLeSum B F.coord)) b ∈ subalgebraInProof_24 B (valInvSubtype B hy F.origin) c := by
    intro c a b
    rw [hchart]
    obtain ⟨u, hu⟩ : IsUnit (arithmeticAbelianHeights_10 (π.denCoord.minor π.base) b) := by
      unfold arithmeticAbelianHeights_10
      split_ifs
      exacts [isUnit_one, π.isUnitDenCoord]
    have hmem : (((valInvSubtype B hy F.origin a * (valInvSubtype B hy F.origin c)⁻¹ :
        (submoduleLeSum B F.coord)ˣ) : submoduleLeSum B F.coord) : K) ∈ chartImpl B F.coord c := by
      rw [mulIdentity_638]
      exact chartMembership F.coord a c
    have hvImpl := π.denCoord.fieldMemChart hy π.base b hmem
    rw [← he, ← hu] at hvImpl
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) hvImpl
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → submoduleLeSum B F.coord),
      (∀ i, u i ∈ subalgebraInProof_24 B (valInvSubtype B hy F.origin) c ∧
        v i ∈ subalgebraInProof_24 B (valInvSubtype B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (submoduleLeSum B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := hspanImpl c a
    exact ⟨m, u, v, fun i => ⟨(hchart c _).2 (huv i).1, (hchart c _).2 (huv i).2⟩, h⟩
  let : Algebra (submoduleLeSum B F.coord) (T ⊗[B] submoduleLeSum B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, h6Impl, -, h8Impl⟩ := hd B (submoduleLeSum B F.coord) T
    (T ⊗[B] submoduleLeSum B F.coord) F.carrierInProof_3 g F.order (F.order + 2)
    (idealMvPolynomial_18 B T F.coord) (valInvSubtype B hy F.origin) (coordInProof_4 F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => hsmImpl c (π.smooth c)) hrepr hsum hinj hcoord (hvan 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, h6Impl, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [h8Impl]
    exact he v i

end Arithmetic.AbelianHeights.MinorPatches
