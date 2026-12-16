module
public import P.ThetaNullHeights.PDerivationLifts.MatrixConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem charPInProof_3 (p : ℕ) [CharP K p] (C : Subalgebra R K) : CharP C p :=
  ⟨fun x ↦ by rw [← CharP.cast_eq_zero_iff K p x, ← Subtype.val_inj]; rfl⟩

private theorem isLocalizationIsUnit (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (c : ι) :
    IsLocalization ((IsUnit.submonoid S).comap (algebraMap (𝒟.liftedAlgebraHsurj c) S)) S where
  map_units τ := τ.2
  surj z := by
    obtain ⟨τ, hτ, hu, hz⟩ := 𝒟.exists_unit c z
    exact ⟨(⟨τ * z, hz⟩, ⟨⟨τ, hτ⟩, hu⟩), mul_comm z τ⟩
  exists_of_eq h := ⟨1, by rw [Subtype.val_injective h]⟩

theorem chartCharP : ArithmeticCondition_128 := by
  intro hJImpl p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ c
  let L := 𝒟.liftedAlgebraHsurj c
  let C := 𝒟.chartImpl c
  have := charPInProof_3 p C
  have := 𝒟.smooth c
  let π : L →+* C := (𝒟.red.comp L.val.toRingHom).codRestrict C fun v ↦ 𝒟.hRedMemGrade c v v.2
  have hπ : π.comp (algebraMap B L) = (algebraMap R C).comp 𝒟.base :=
    RingHom.ext fun b ↦ Subtype.ext (𝒟.polynomialIdentityEqAlgebraMap_2 b)
  obtain ⟨δ₁, hδ₁, e₁⟩ := hJImpl p B L C π (algebraMap R C ε) (fun b ↦ algebraMap R C (δ b))
    (hπ ▸ hδ.map (algebraMap R C))
  have := isLocalizationIsUnit 𝒟 c
  have := Algebra.FormallySmooth.of_isLocalization
    (Rₘ := S) ((IsUnit.submonoid S).comap (algebraMap L S))
  obtain ⟨δ', hLe_2, e'⟩ := hJImpl p L S K 𝒟.red (algebraMap R K ε) (fun v ↦ δ₁ v) (hδ₁.map (algebraMap C K))
  refine ⟨δ', hLe_2, fun b ↦ ?_, fun v hvImpl ↦ ?_⟩
  · exact (e' (algebraMap B L b)).trans (congrArg Subtype.val (e₁ b))
  · exact (e' ⟨v, hvImpl⟩) ▸ (δ₁ ⟨v, hvImpl⟩).2

end Arithmetic.AbelianHeights.PDerivationLifts
