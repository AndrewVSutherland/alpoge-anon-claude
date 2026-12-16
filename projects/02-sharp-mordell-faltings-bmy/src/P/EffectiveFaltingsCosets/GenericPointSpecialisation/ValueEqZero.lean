module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CharZeroCharZeroOfInjectiveAlgebra

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointLamCondition
open MvPolynomial
open scoped WithZero

theorem valueLeOne {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous ρ) (ω : LogForms ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (hLe_84 : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (hLe_144 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.AevalCondition o ξ) (a : Fin ω.g) : w (ω.value a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have hb0Impl : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using hb0Impl)).mpr (hb l)
  rw [LogForms.valueEqAeval hρ ho hb0Impl a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (CharZeroMvPolynomialCondition_18.valuationLeOne_5 w hk _ hx _) ?_
  split_ifs with hl
  · exact hLe_144 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b hb0Impl l hl) hb0Impl)
  · exact hLe_84 _ (hx l)

theorem valueEqZero_716 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous ρ) (ω : LogForms ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.AevalCondition (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.value a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let dotProductInProof : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range dotProductInProof) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let submoduleMatrix_6 : K := dotProductInProof none
  let algebraMapRatFunc : Fin n → Fin (r + 1) → K := fun j l => dotProductInProof (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ algebraMapRatFunc j := fun j => rfl
  have hsK : Transcendental E submoduleMatrix_6 := fun h => halg (h.algebraMap (A := L))
  have hAevalConditionIdentity_4 : ∀ j, ω.AevalCondition (o j) (algebraMapRatFunc j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, hEImpl, hws, hres, hD, hc, hDrestrict⟩ :=
    CharZeroMvPolynomialCondition_18.mulLeOne_6 hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, hLe_84, hLe_144, hTotalDegreeLeS⟩ := CharZeroMvPolynomialCondition_18.oneStrictBound_18 w hπ hEImpl hres hD hc hDrestrict
  let derivationRestrictScalars_2 : Derivation E K K := δ.restrictScalars E
  obtain ⟨endInProof_3, hDl⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := L) derivationRestrictScalars_2
  have padicValNatInProof_3 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => hEImpl (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact padicValNatInProof_3 _
  have htrImpl : ∀ j a, ω.value a (o j) (x j) endInProof_3 = algebraMap K L (ω.value a (o j) (algebraMapRatFunc j) derivationRestrictScalars_2) := fun j a => by
    simp only [LogForms.value, map_sum, map_mul, hxK, Function.comp_apply, hDl, aeval_algebraMap_apply]
  have hsum : derivationRestrictScalars_2 submoduleMatrix_6 = ∑ j, ∑ a, μ j a • ω.value a (o j) (algebraMapRatFunc j) derivationRestrictScalars_2 := by
    apply (algebraMap K L).injective
    have h1 : endInProof_3 (algebraMap K L submoduleMatrix_6) = ∑ j, ∑ a, μ j a • ω.value a (o j) (x j) endInProof_3 := hs endInProof_3
    rw [hDl] at h1
    rw [h1]
    simp only [htrImpl, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let derivationMk_4 : Derivation k K K := derivationRestrictScalars_2.restrictScalars k
  have hvalImpl : ∀ j a, w (ω.value a (o j) (algebraMapRatFunc j) derivationRestrictScalars_2) ≤ 1 := fun j a =>
    valueLeOne hρ ω w hk derivationMk_4 hLe_84 hLe_144 (hAevalConditionIdentity_4 j) a
  have hle : w (derivationRestrictScalars_2 submoduleMatrix_6) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (padicValNatInProof_3 _) (hvalImpl j a)
  exact (hTotalDegreeLeS submoduleMatrix_6 hws).not_ge hle

end Corollaries.LogCotangent.PointLamCondition
