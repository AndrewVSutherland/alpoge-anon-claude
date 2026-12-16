import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableConditionCountPData
import P.ShafarevichVarieties.EffectiveVarietyCounts.LtPowSelfPowLePowRight
import P.ShafarevichVarieties.EffectiveVarietyCounts.Val
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C Set Module

namespace ProjectiveVarieties.L

theorem computableSuccMap : ConductorGenConditionEffectiveData → NumberFieldHeightCondition_8 := by
  intro o
  obtain ⟨q, isAdicCompleteIdeal, hq⟩ := o.effectiveInProof_10
  have ad := fun {f g} a b => ((o.searchInProof f g).2 a b).1
  refine ⟨fun s => (s + 2) * (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) + q (s + 1) * s + (q (s + 1) + (s + 1 + 1)),
    ad (C.NormedAddCommGroupNormedSpace_6.renameEqCoeff o.searchInProof isAdicCompleteIdeal) (ad (isAdicCompleteIdeal.comp Computable.succ) (Computable.succ.comp Computable.succ)), ?_⟩
  rintro s N n d k T p K J _ _ _ φ G y τ B l b ⟨evalEqZero_3, R₀, _, _, x₀, hEffective_16, -, aMemIntermediateField, -⟩ ⟨e, -, χ, a, f, hYIdentity, hχ, ha, hf, h, h'⟩ hτ
  obtain ⟨A, rfl⟩ : ∃ A : Algebra K ℂ, @algebraMap K ℂ _ _ A = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨L, a', f', fd, dg, rfl, rfl⟩ := C.NormedAddCommGroupNormedSpace_6.algebraMapIdentity_4 (s := s + 2) ⟨by omega, by omega, by omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega⟩
    (fun i => (ha i).2) hf
  obtain ⟨χ', rfl, hENNRealIdentity_7, normBoundInProof_13⟩ := C.NormedAddCommGroupNormedSpace_6.existsMvPolynomialAeval_2 o.searchInProof_4 hχ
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
  obtain ⟨t, t₁, t₂⟩ := C.NormedAddCommGroupNormedSpace_6.aevalDistinct_2 (a := a') (fun i => (ha i).1.of_map (algebraMap L ℂ).injective) integrableGt.1.1 integrableGt.2
    (fun H u => (((o.sat N L _).2.2.2.1 R _ _).1.2 on).2 H ((C.NormedAddCommGroupNormedSpace_6.valuationBound_4 o.toCramerGeneratesSolutionsGlobalData instFam.2.1 H).2 u)) (fun H m u z => (C.NormedAddCommGroupNormedSpace_6.valuationBound_4 o.toCramerGeneratesSolutionsGlobalData instFam.2.1 H).1 ((integrableGt.1.2 H m u).2 z)) h h'
  have pos : 0 < (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) := Nat.pow_pos (by omega)
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  beta_reduce
  generalize (s + 2) ^ (2 * ((s + 2) * (s + 2) ^ (s + 2))) = E at pos dg ⊢
  have cardInProof_2 : E ≤ (s + 2) * E := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨L, R, inferInstance, existsNumberFieldFinrank, inferInstance, inferInstance, inferInstance, j ∘ x₀, t, χ', ?_, ⟨fun H m u => ?_, integrableGt.2⟩, t₁,
    fun z => hYIdentity (by rw [z, map_zero]), t₂, hENNRealIdentity_7.trans ((subgroupEquiv_4.integralBound r2 k).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun α => (C.NormedAddCommGroupNormedSpace_6.ackBound (A := 0) (s := s + finrank ℚ K) (by omega) b hτ (hq (s + 1) (k + 1) p K τ _ (by omega) (normBoundInProof_13 α))).trans
      (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans b))⟩
  · exact (finrank_mul_finrank ℚ K L).ge.trans ((subgroupEquiv_4.evalGtIdentity (subgroupEquiv_4.rangeInclusion _) (dg.trans (subgroupEquiv_4.integralBound r2 E))).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [← (o.field N K L _).2.1, ← g₁]
    exact integrableGt.1.2 H m u
  · rw [zero_add]
    exact_mod_cast (subgroupEquiv_4.evalGtIdentity (subgroupEquiv_4.integralBound r2 _) (subgroupEquiv_4.ad r2 (subgroupEquiv_4.integralBound r2 s) (subgroupEquiv_4.rangeInclusion _))).trans (Nat.pow_le_pow_right (by omega) (by omega))

end ProjectiveVarieties.L
