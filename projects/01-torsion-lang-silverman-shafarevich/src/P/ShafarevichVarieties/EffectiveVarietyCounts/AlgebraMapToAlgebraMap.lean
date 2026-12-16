import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.Val
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B Set Module

theorem algebraMapToAlgebraMap : ConductorGenConditionEffectiveData → NumberFieldFinrankCondition_84 := by
  intro o
  obtain ⟨q, isAdicCompleteIdeal, hq⟩ := o.effectiveInProof_10
  refine ⟨_, NormedAddCommGroupNormedSpace_6.renameEqCoeff o.searchInProof isAdicCompleteIdeal, ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨evalEqZero_3, R₀, _, _, x₀, hEffective_16, -, aMemIntermediateField, -⟩ ⟨e, -, χ, a, f, hYIdentity, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := NormedAddCommGroupNormedSpace_6.algebraMapIdentity_4 (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, hENNRealIdentity_7, normBoundInProof_13⟩ := NormedAddCommGroupNormedSpace_6.existsMvPolynomialAeval_2 o.searchInProof_4 hχ
  have existsNumberFieldFinrank := NumberField.of_module_finite K L
  obtain ⟨⟨R, _, _, j, li⟩, up⟩ := (o.effectiveInProof N d K R₀ J G x₀ evalEqZero_3.1 hEffective_16).2.2.2 L (algebraMap K L)
  obtain ⟨integrableGt, -⟩ := up R j aMemIntermediateField li
  obtain ⟨g₁, -, -, g₂⟩ := (o.gen N K J G).2.2.2 L (algebraMap K L)
  have instFam := g₂ n d 0 0 evalEqZero_3
  have mm : ∀ (M : ℕ) (P : AddSubmonoidSubmoduleCarrier M K), map (algebraMap K ℂ) P = map (algebraMap L ℂ) (map (algebraMap K L) P) := fun M P => by
    rw [map_map, ← IsScalarTower.algebraMap_eq]
  have bbImpl : toAffinePoint (algebraMap K ℂ) G = toAffinePoint (algebraMap L ℂ) (toAffinePoint (algebraMap K L) G) := funext fun i => mm N (G i)
  have ev : ∀ (M : ℕ) (P : AddSubmonoidSubmoduleCarrier M L) (u : Fin M → ℂ), eval u (map (algebraMap L ℂ) P) = aeval u P := fun M P u => eval_map _ u P
  rw [bbImpl] at h h'
  rw [mm] at h
  simp only [ev] at h h'
  have on : subringInProof_3 (gen (toAffinePoint (algebraMap K L) G)) (algebraMap L R) (j ∘ x₀) := (o.effectiveInProof N d L R J _ _ instFam.1 integrableGt).1.1
  obtain ⟨t, t₁, t₂⟩ := NormedAddCommGroupNormedSpace_6.aevalDistinct_2 (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) integrableGt.1.1 integrableGt.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((NormedAddCommGroupNormedSpace_6.valuationBound_4 o.toCramerGeneratesSolutionsGlobalData instFam.2.1 H).2 u)) (fun H m u z => (NormedAddCommGroupNormedSpace_6.valuationBound_4 o.toCramerGeneratesSolutionsGlobalData instFam.2.1 H).1 ((integrableGt.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  refine ⟨L, R, inferInstance, existsNumberFieldFinrank, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, integrableGt.2⟩, t₁, fun z => hYIdentity (by rw [z, map_zero]), t₂,
    (hENNRealIdentity_7.trans ((by omega : k ≤ s + 2).trans (Nat.le_mul_of_pos_right _ pos))).trans (Nat.le_add_right _ _),
    fun α => NormedAddCommGroupNormedSpace_6.ackBound (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (normBoundInProof_13 α))⟩
  · exact ((finrank_mul_finrank ℚ K L).ge.trans (Nat.mul_le_mul (by omega) dg)).trans (Nat.le_add_right _ _)
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact integrableGt.1.2 H m u
end ProjectiveVarieties.C
