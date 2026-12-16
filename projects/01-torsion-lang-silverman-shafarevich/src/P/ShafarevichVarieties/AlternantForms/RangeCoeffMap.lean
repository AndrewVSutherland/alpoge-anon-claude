import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.SubalgebraPowMem
import P.ShafarevichVarieties.AlternantForms.InclusionSubalgebra

set_option autoImplicit false
namespace ProjectiveVarieties
open SmoothHypersurfaces.IsSymmMatrixCondition MvPolynomial

theorem rangeCoeffMap : InrGtFlowData → SmoothHypersurfaces.NormedAddCommGroupInnerProduct_6 → ValuationStrictCondition → NumberFieldMvPolynomialCondition_5 := by
  intro evalEqPow gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := evalEqPow.hMap_13 N n d a b E _ _ hF
  obtain ⟨ε, -, algebraMapIdentity_3⟩ := (evalEqPow.valueEqZero_11 s N d).1
  have supportEqUpdate := fun (A : Type) [CommRing A] [Algebra k A] (F : LieSubmoduleSubmoduleCondition_2 s N A) D => ((evalEqPow.aevalInProof s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (subringGtCoeff _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi logHeightInProof_9 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := transitionMapImpl (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← logHeightInProof_9, coeff_map]; rfl
  have evalEqZero_3 := hT _ (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA).val.toRingHom (valueEqZero_11 d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [toAffinePoint, coeff_map, algebraMapIdentity_3, algebraMapIdentity_3, cG]; rfl)
  obtain ⟨q, y, y0Impl, hy⟩ := rangeEqTop A' fg
  let _ := (Subalgebra.inclusion (LieSubmoduleSubmoduleCondition_5.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := LieSubmoduleSubmoduleCondition_5.detLog A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (finrankBound A' (D j) (hD j).1)
    (finrankBound _ (D j) (LieSubmoduleSubmoduleCondition_5.intermediateFieldAlgebraicNumbers A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) evalEqZero_3
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := LieSubmoduleSubmoduleCondition_5.oneLeFinrank A' eA le e0 hi
  have h1 : toAffinePoint (φ.comp (Subalgebra.inclusion le') : LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA →+* ℂ) (valueEqZero_11 d G) = toAffinePoint (φ : A →+* ℂ) (valueEqZero_11 d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [toAffinePoint, toAffinePoint, coeff_map, coeff_map, algebraMapIdentity_3, algebraMapIdentity_3]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, toAffinePoint (φ.comp (Subalgebra.inclusion le') : LieSubmoduleSubmoduleCondition_5.localizationAwayMap A' eA →+* ℂ) (valueEqZero_11 d (supportMonomial_4 (finrankBound _ (D j) (LieSubmoduleSubmoduleCondition_5.intermediateFieldAlgebraicNumbers A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • toAffinePoint (φ : A →+* ℂ) (valueEqZero_11 d (supportMonomial_4 (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • toAffinePoint (φ : A →+* ℂ) (valueEqZero_11 d (supportMonomial_4 (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, toAffinePoint, coeff_map, algebraMapIdentity_3, supportEqUpdate, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, toAffinePoint, coeff_map, algebraMapIdentity_3, supportEqUpdate]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => supportMonomial_17 d θ F φ (δ i)).2.2.1 (M.map φ)
  have h6Impl : φ M.det = (M.map φ).det := φ.map_det M
  rw [maxLeRange, mul_comm, h6Impl, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [y0Impl, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg SmoothHypersurfaces.matrixGram (_root_.funext fun j => ?_))) h7
  simp only [supportMonomial_17]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end ProjectiveVarieties
