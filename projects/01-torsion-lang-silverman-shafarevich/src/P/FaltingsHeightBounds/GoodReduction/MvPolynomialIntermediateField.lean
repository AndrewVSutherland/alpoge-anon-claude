module
public import P.FaltingsHeightBounds.GoodReduction.GoodReduction2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8
open Polynomial

section NumberFieldInfinitePlaceCondition_5
variable {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (u : Fin n → K)

def mvPolynomialIntermediateField : MvPolynomial (Fin n) L →+* IntermediateField.adjoin L (Set.range u) :=
  (MvPolynomial.aeval fun i => (⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin L (Set.range u))).toRingHom

theorem mvPolynomialAeval_61 (P : MvPolynomial (Fin n) L) :
    (mvPolynomialIntermediateField (L := L) u P : K) = MvPolynomial.aeval u P := by
  change (IntermediateField.adjoin L (Set.range u)).val (MvPolynomial.aeval _ P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem injectiveInProof_163 (hu : AlgebraicIndependent L u) : Function.Injective (mvPolynomialIntermediateField (L := L) u) :=
  fun P Q h => hu (by rw [← mvPolynomialAeval_61, ← mvPolynomialAeval_61, h])

theorem mvPolynomialDistinct_2 (x : K) (hx : x ∈ IntermediateField.adjoin L (Set.range u)) :
    ∃ P Q : MvPolynomial (Fin n) L, MvPolynomial.aeval u Q ≠ 0 ∧
      MvPolynomial.aeval u Q * x = MvPolynomial.aeval u P := by
  let S : IntermediateField L K :=
    { carrier := {x | ∃ P Q : MvPolynomial (Fin n) L, MvPolynomial.aeval u Q ≠ 0 ∧
        MvPolynomial.aeval u Q * x = MvPolynomial.aeval u P}
      mul_mem' := by
        rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_mul, map_mul, ← e₁, ← e₂]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩
      inv_mem' := by
        rintro x ⟨P, Q, h, e⟩
        by_cases hx : x = 0
        · exact ⟨0, 1, by simp, by simp [hx]⟩
        refine ⟨Q, P, ?_, ?_⟩
        · rw [← e]
          exact mul_ne_zero h hx
        · rw [← e]
          field_simp }
  have hle : IntermediateField.adjoin L (Set.range u) ≤ S :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩)
  exact hle hx

theorem mvPolynomialEqAlgebraMap (s : Finset (IntermediateField.adjoin L (Set.range u))) :
    ∃ Q : MvPolynomial (Fin n) L, mvPolynomialIntermediateField (L := L) u Q ≠ 0 ∧
      ∀ e ∈ s, mvPolynomialIntermediateField (L := L) u Q * e ∈ Set.range (mvPolynomialIntermediateField (L := L) u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert e s he ih =>
    obtain ⟨Q, hQ, hs⟩ := ih
    obtain ⟨P₁, Q₁, hQ₁, e₁⟩ := mvPolynomialDistinct_2 u (e : K) e.2
    have hCoeffs : mvPolynomialIntermediateField (L := L) u Q₁ ≠ 0 := by
      intro h
      apply hQ₁
      rw [← mvPolynomialAeval_61, h]
      rfl
    have e₁' : mvPolynomialIntermediateField (L := L) u Q₁ * e = mvPolynomialIntermediateField (L := L) u P₁ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, mvPolynomialAeval_61, mvPolynomialAeval_61, e₁]
    refine ⟨Q * Q₁, by rw [map_mul]; exact mul_ne_zero hQ hCoeffs, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨Q * P₁, by rw [map_mul, map_mul, mul_assoc, e₁']⟩
    · obtain ⟨P, hP⟩ := hs x hx
      exact ⟨P * Q₁, by rw [map_mul, map_mul, hP]; ring⟩

end NumberFieldInfinitePlaceCondition_5

theorem intermediateFieldAdjoin_15 : CharZeroAlgebraicIndependent_8 := by
  intro L K _ _ _ _ n u hu hfin
  classical
  set E := IntermediateField.adjoin L (Set.range u) with hE
  set ψ := mvPolynomialIntermediateField (L := L) u with coeffsInProof
  have hψ := injectiveInProof_163 u hu
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  obtain ⟨realInProof_3, hθ₀⟩ := Field.exists_primitive_element E K
  have hIsIntegralEqOfFinite_3 : IsIntegral E realInProof_3 := .of_finite E realInProof_3
  set g := minpoly E realInProof_3 with hg
  have hgm : g.Monic := minpoly.monic hIsIntegralEqOfFinite_3
  obtain ⟨Q, hQ, hQs⟩ := mvPolynomialEqAlgebraMap u g.coeffs
  set c := ψ Q with hc
  set θ : K := algebraMap E K c * realInProof_3 with hθ
  set submoduleZMod := g.scaleRoots c with hfE
  have hSubmoduleZModEqMonicScaleRootsIff : submoduleZMod.Monic := (monic_scaleRoots_iff c).2 hgm
  have hAevalEqScaleRootsAevalEqZero : aeval θ submoduleZMod = 0 := scaleRoots_aeval_eq_zero (minpoly.aeval E realInProof_3)
  have hSubmoduleZModEqBy_3 : ∀ i, submoduleZMod.coeff i ∈ Set.range ψ := by
    intro i
    rw [hfE, coeff_scaleRoots]
    by_cases hi : g.coeff i = 0
    · exact ⟨0, by simp [hi]⟩
    rcases Nat.lt_or_ge i g.natDegree with hlt | hgeImpl
    · obtain ⟨P, hP⟩ := hQs _ (coeff_mem_coeffs hi)
      obtain ⟨k, hk⟩ : ∃ k, g.natDegree - i = k + 1 := ⟨g.natDegree - i - 1, by omega⟩
      refine ⟨P * Q ^ k, ?_⟩
      rw [map_mul, map_pow, hP, ← hc, hk, pow_succ]
      ring
    · have hdi : i = g.natDegree := le_antisymm (le_natDegree_of_ne_zero hi) hgeImpl
      refine ⟨1, ?_⟩
      rw [map_one, hdi, Nat.sub_self, pow_zero, mul_one, hgm.coeff_natDegree]
  obtain ⟨f, hf⟩ := (mem_lifts submoduleZMod).1 ((lifts_iff_coeff_lifts submoduleZMod).2 hSubmoduleZModEqBy_3)
  have hfm : f.Monic := monic_of_injective hψ (hf ▸ hSubmoduleZModEqMonicScaleRootsIff)
  have hc0 : algebraMap E K c ≠ 0 := (map_ne_zero_iff _ (algebraMap E K).injective).2 hQ
  have hIntermediateFieldEqTop_20 : IntermediateField.adjoin E {θ} = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_simple_le_iff]
    have h : realInProof_3 = algebraMap E K c⁻¹ * θ := by
      rw [hθ, map_inv₀, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [h]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self E θ)
  have hintInProof : IsIntegral E θ := .of_finite E θ
  have hminImpl : minpoly E θ = submoduleZMod := by
    obtain ⟨r, hr⟩ := minpoly.dvd E θ hAevalEqScaleRootsAevalEqZero
    have hmm := minpoly.monic hintInProof
    have hrm : r.Monic := hmm.of_mul_monic_left (hr ▸ hSubmoduleZModEqMonicScaleRootsIff)
    have hdegImpl : (minpoly E θ).natDegree = submoduleZMod.natDegree := by
      rw [hfE, natDegree_scaleRoots, ← IntermediateField.adjoin.finrank hintInProof,
        ← IntermediateField.adjoin.finrank hIsIntegralEqOfFinite_3, hIntermediateFieldEqTop_20, hθ₀]
    have hr0 : r.natDegree = 0 := by
      have h := congrArg natDegree hr
      rw [hmm.natDegree_mul hrm] at h
      omega
    rw [hr, eq_one_of_monic_natDegree_zero hrm hr0, mul_one]
  have hsep : submoduleZMod.Separable := hminImpl ▸ Algebra.IsSeparable.isSeparable E θ
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨D, hD, hDs⟩ := mvPolynomialEqAlgebraMap u (a.coeffs ∪ b.coeffs)
  have hlift : ∀ p : E[X], (∀ x ∈ p.coeffs, ψ D * x ∈ Set.range ψ) →
      ∃ P : (MvPolynomial (Fin n) L)[X], P.map ψ = C (ψ D) * p := by
    intro p hp
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    rw [coeff_C_mul]
    by_cases hi : p.coeff i = 0
    · exact ⟨0, by simp [hi]⟩
    · exact hp _ (coeff_mem_coeffs hi)
  obtain ⟨A, hA⟩ := hlift a fun x hx => hDs x (Finset.mem_union_left _ hx)
  obtain ⟨B, hB⟩ := hlift b fun x hx => hDs x (Finset.mem_union_right _ hx)
  have hcomp : (algebraMap E K).comp ψ = (MvPolynomial.aeval u).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [coeffsInProof, mvPolynomialIntermediateField]
    · simp [coeffsInProof, mvPolynomialIntermediateField]
  refine ⟨θ, f, A, B, D, ?_, hfm, ?_, ?_, ?_⟩
  · rw [← IntermediateField.adjoin_adjoin_left, hIntermediateFieldEqTop_20, IntermediateField.restrictScalars_top]
  · rw [← hcomp, ← eval₂_map, hf, ← aeval_def]
    exact hAevalEqScaleRootsAevalEqZero
  · apply map_injective ψ hψ
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hA, hB, hf,
      Polynomial.map_C, mul_assoc, mul_assoc, ← mul_add, hab, mul_one]
  · rintro rfl
    exact hD (map_zero ψ)

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4.NumberFieldMvPolynomialCondition_8
