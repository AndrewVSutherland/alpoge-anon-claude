module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CharZeroMvPolynomialCondition_6
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace derivationEqAlgebraMap_2

def gramEqDet (ω : LogForms ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) : Derivation E K K →ₗ[K] K where
  toFun D := ∑ a, lam a • ω.value a o ξ D
  map_add' D D' := by
    simp only [LogForms.value, Derivation.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c D := by
    simp only [LogForms.value, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

theorem lamIdentity_33 (ω : LogForms ρ) {E K : Type} [Field E] [Field K] [Algebra k K] [Algebra E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (lam : Fin ω.g → E) (D : Derivation E K K) :
    gramEqDet ω o ξ lam D = ∑ a, lam a • ω.value a o ξ D := rfl

end derivationEqAlgebraMap_2

open derivationEqAlgebraMap_2 in
theorem derivationEqAlgebraMap_2 [CharZero k] (ω : LogForms ρ) (hω : ω.Closed)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.AevalCondition o ξ)
    (hK : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (hlam : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value a o ξ v = 0) :
    ∃ (m : ℕ) (y : Fin m → C) (t : Fin p → Fin m → C), ∀ (D : Derivation E K K) i,
      ∑ a, lam i a • ω.value a o ξ D = ∑ j, algebraMap C K (t i j) * D (algebraMap C K (y j)) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E C x, IsScalarTower.algebraMap_apply k E K x,
      IsScalarTower.algebraMap_apply E C K]
  obtain ⟨m, y, hy⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := C) hK
  have hIsIntegralIdentity : AlgebraicIndependent E (algebraMap C K ∘ y) :=
    hy.1.map' (f := IsScalarTower.toAlgHom E C K) (algebraMap C K).injective
  choose arithmeticInProof_15 hDj using fun j =>
    FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (C := K) (K := K) hIsIntegralIdentity fun l => if l = j then (1 : K) else 0
  have hAlgebraMapIdentity_116 : ∀ j l, arithmeticInProof_15 j (algebraMap C K (y l)) = if l = j then 1 else 0 := hDj
  have hkill : ∀ d : Derivation E K K, (∀ l, d (algebraMap C K (y l)) = 0) → ∀ i, gramEqDet ω o ξ (lam i) d = 0 := by
    intro d hd i
    have hMvPolynomialIdentity_5 : ∀ f : C, d (algebraMap C K f) = 0 := fun f =>
      FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (d.compAlgebraMap C) (S := Set.range y)
        (by rintro _ ⟨l, rfl⟩; exact hd l) (hy.isAlgebraic_field.isAlgebraic f)
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal d hMvPolynomialIdentity_5
    have hfunImpl : (⇑v : K → K) = ⇑d := funext hvImpl
    have h := hlam v i
    rw [hfunImpl] at h
    exact h
  have hconst : ∀ i j, ∃ c : C, algebraMap C K c = gramEqDet ω o ξ (lam i) (arithmeticInProof_15 j) := by
    intro i j
    refine RingHom.mem_range.mp (hC _ fun v => ?_)
    set v' : Derivation k K K := v.restrictScalars k
    set D' : Derivation k K K := (arithmeticInProof_15 j).restrictScalars k
    have hclImpl := fun a => hω K o ξ hξ a v' D'
    obtain ⟨w, hw⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := k) (C := E) (K := K) ⁅v', D'⁆ fun f => by
      rw [Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [(arithmeticInProof_15 j).map_algebraMap, map_zero, IsScalarTower.algebraMap_apply E C K, v.map_algebraMap, map_zero,
        sub_zero]
    have hw0 := hkill w (fun l => by
      rw [hw, Derivation.commutator_apply]
      simp only [v', D', Derivation.restrictScalars_apply]
      rw [hAlgebraMapIdentity_116, v.map_algebraMap, map_zero, sub_zero]
      split_ifs <;> simp) i
    have hDerivationIdentity_12 : (⇑w : K → K) = ⇑(⁅v', D'⁆ : Derivation k K K) := funext hw
    have hv0Impl := hlam v i
    calc v (gramEqDet ω o ξ (lam i) (arithmeticInProof_15 j)) = ∑ a, lam i a • v (ω.value a o ξ (arithmeticInProof_15 j)) := by
          rw [lamIdentity_33, map_sum]
          exact Finset.sum_congr rfl fun a _ => v.map_smul_of_tower _ _
      _ = ∑ a, lam i a • (arithmeticInProof_15 j (ω.value a o ξ v) + ω.value a o ξ w) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hDerivationIdentity_12, ← hclImpl a]
          simp only [v', D', Derivation.coe_restrictScalars]
          ring_nf
      _ = arithmeticInProof_15 j (∑ a, lam i a • ω.value a o ξ v) + gramEqDet ω o ξ (lam i) w := by
          rw [lamIdentity_33, map_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by rw [smul_add, (arithmeticInProof_15 j).map_smul]
      _ = 0 := by rw [hv0Impl, map_zero, hw0, zero_add]
  choose t ht using hconst
  refine ⟨m, y, t, fun D i => ?_⟩
  have happ : ∀ x, (∑ j, D (algebraMap C K (y j)) • arithmeticInProof_15 j) x = ∑ j, D (algebraMap C K (y j)) * arithmeticInProof_15 j x := by
    intro x
    change Derivation.coeFnAddMonoidHom (∑ j, D (algebraMap C K (y j)) • arithmeticInProof_15 j) x = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hd := hkill (D - ∑ j, D (algebraMap C K (y j)) • arithmeticInProof_15 j) (fun l => by
    rw [Derivation.sub_apply, happ]
    simp [hAlgebraMapIdentity_116, Finset.sum_ite_eq]) i
  rw [map_sub, map_sum, sub_eq_zero] at hd
  simp only [map_smul, smul_eq_mul] at hd
  rw [← lamIdentity_33, hd]
  exact Finset.sum_congr rfl fun j _ => by rw [ht, mul_comm]

end Corollaries.LogCotangent.CharZeroMvPolynomialCondition_6
