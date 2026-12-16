module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition
public import P.AbcRelativeForms.PadicValuations.HeightOneSpectrum2

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide
open NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.BlowupSubstitution

theorem gMemSubgroup_3 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PrImpl L)
    (g : L ≃ₐ[ℚ] L) (hg : ValuationCondition_2 w g) : g ∈ subgroupInProof_40 w := by
  intro x
  have h2 := hg _ (w.valuation_le_one (K := L) x)
  have e : g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x = algebraMap (𝓞 L) L (g • x - x) := by
    rw [map_sub]; rfl
  rw [e] at h2
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w _).mp h2

theorem toRingHomToAlgebra_2 : NumberFieldIsGaloisCondition_7 := by
  intro L F _ _ _ _ _ σ w P q γ hoverImpl hgen hvalImpl y
  letI : Algebra F L := σ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  haveI : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  have hlo : P.asIdeal = w.asIdeal.under (𝓞 F) := by
    ext z
    change _ ↔ algebraMap (𝓞 F) (𝓞 L) z ∈ w.asIdeal
    have e : σ (algebraMap (𝓞 F) F z) = algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) z) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 F) F L]; rfl
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P z,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w, hvalImpl, e]
  haveI : w.asIdeal.LiesOver P.asIdeal := ⟨hlo⟩
  have hordImpl := valuationIdentityEqAsIdeal_2 w P (q : F)
  rw [map_natCast, valuationIdentityEqAsIdeal_3 w q hoverImpl, asIdealEqCard] at hordImpl
  have hcard : Nat.card (w.asIdeal.inertia (L ≃ₐ[F] L)) = P.asIdeal.ramificationIdx' w.asIdeal := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal w.asIdeal (L ≃ₐ[F] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) P.asIdeal w.asIdeal]
  have he : (P.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
  let ρ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun g => g.restrictScalars ℚ, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective ℚ
  let J := (w.asIdeal.inertia (L ≃ₐ[F] L)).map ρ
  have iooCarrier_6 : J ≤ Subgroup.zpowers γ := by
    rintro _ ⟨g, hg, rfl⟩
    exact hgen.2 _ (heightOneSpectrumExistsPrimeCompl w _ fun x => hg x)
  have submoduleSize_26 : Subgroup.zpowers γ = subgroupInProof_40 w :=
    le_antisymm ((Subgroup.zpowers_le).mpr (gMemSubgroup_3 w γ hgen.1))
      fun g hg => hgen.2 g (heightOneSpectrumExistsPrimeCompl w g hg)
  have submoduleMatrix_215 : Nat.card (Subgroup.zpowers γ) = Nat.card (subgroupInProof_40 w) := by rw [submoduleSize_26]
  haveI : (J.subgroupOf (Subgroup.zpowers γ)).Normal := Subgroup.normal_of_comm _
  have hidx := Subgroup.card_mul_index (J.subgroupOf (Subgroup.zpowers γ))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe iooCarrier_6).toEquiv, Subgroup.card_map_of_injective hρ, hcard,
    submoduleMatrix_215] at hidx
  have hk : (valuationIdentity P (q : F)).toNat = (J.subgroupOf (Subgroup.zpowers γ)).index := by
    have h1 : valuationIdentity P (q : F) = ((J.subgroupOf (Subgroup.zpowers γ)).index : ℤ) := by
      refine mul_left_cancel₀ he ?_
      rw [valuationIdentity, ← hordImpl, ← hidx]
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hmem := Subgroup.pow_index_mem (J.subgroupOf (Subgroup.zpowers γ))
    (⟨γ, Subgroup.mem_zpowers γ⟩ : Subgroup.zpowers γ)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at hmem
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp hmem
  rw [hk, ← hg]
  exact g.commutes y

end Arithmetic.WittVectorMethod.NumberFieldSide
