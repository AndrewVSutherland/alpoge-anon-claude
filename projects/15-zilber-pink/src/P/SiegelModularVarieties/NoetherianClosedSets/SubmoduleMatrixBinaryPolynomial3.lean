import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

namespace SiegelModularVarieties.F
open MvPolynomial

private theorem isAlgClosedInclusion (S : Set ℂ) (hS : S.Countable) :
    ∃ K' : Subfield ℂ, IsAlgClosed K' ∧ (K' : Set ℂ).Countable ∧ S ⊆ K' := by
  let L := Subfield.closure S
  refine ⟨(algebraicClosure L ℂ).toSubfield, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (R := L) (K := algebraicClosure L ℂ)
  · have hL : Countable L := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max S).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype) le_rfl)
    have hA : Countable {x : ℂ // IsAlgebraic L x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebraic.cardinalMk_le_max L ℂ).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hL) le_rfl)
    have hsetImpl : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [hsetImpl]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem hKKSubset {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    mvPolynomialIsHomogeneous_3 θ K₁ ⊆ mvPolynomialIsHomogeneous_3 θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end SiegelModularVarieties.F

theorem SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial_4 : SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.BinaryPolynomialImpl → SiegelModularVarieties.F.subIff → SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition := by
  open SiegelModularVarieties.F MvPolynomial in
  intro hN1 _ _ hMulDistinct_2 hP2 hdimLe A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS K hKc infinitePlaceInProof_44 V hV p hp hopt c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, distInProof_16, hspImpl⟩
  have hCountableEqCountableCoeIff : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', hHKK_3, hIsCompactEqImageOfContinuousOn, hsub⟩ := SiegelModularVarieties.F.isAlgClosedInclusion
    ((K : Set ℂ) ∪ Set.range (totalDegreeEqAeval θ c₀ p ∘ j)) (hCountableEqCountableCoeIff.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨hNoethImpl, -⟩ := hMulDistinct_2 A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (isHomogeneousIdentity θ) hNoethImpl
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, hdefImpl, -⟩ := hdimLe A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS
  have hQb : MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl X := (hS.sub X hS.top).2
  obtain ⟨p', hDim_3, hLocIdentity⟩ := hgen W (K' : Set ℂ) hW hIsCompactEqImageOfContinuousOn
  have hDetLogIdentity_5 : p ∈ detLog X θ (K' : Set ℂ) p' := hLocIdentity hpW
  have hHconjIdentity : p' ∈ X := (hLocIdentity hDim_3).1
  have hMulNeZeroDistinct_2 : θ p' c₀ ≠ 0 := by
    intro h0
    have hform : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ mvPolynomialIsHomogeneous_3 θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using hDetLogIdentity_5.2 _ hform (by simpa using h0)
  have logHeightLeNum : ∀ i, totalDegreeEqAeval θ c₀ p' (j i) = totalDegreeEqAeval θ c₀ p (j i) := by
    intro i
    have h := (hWV hDim_3).2 i
    simp only [totalDegreeEqAeval] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' hHKK_3 p' hHconjIdentity).2 c₀ hMulNeZeroDistinct_2).2 (dim X (isHomogeneousIdentity θ) W) |>.mp
    (hmono W _ hLocIdentity)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact logHeightLeNum i
  have hrange : Set.range (totalDegreeEqAeval θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (logHeightLeNum i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have hJImpl : AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K infinitePlaceInProof_44 p' hHconjIdentity).2 c₀ hMulNeZeroDistinct_2).2 _ |>.mpr ⟨_, hJImpl⟩
  have hpp' : detLog X θ K p ⊆ detLog X θ K p' := by
    rintro τ ⟨hXMembership_2, hτ⟩
    exact ⟨hXMembership_2, fun f hf hfp' => hτ f hf (hDetLogIdentity_5.2 f (SiegelModularVarieties.F.hKKSubset θ hKK' hf) hfp')⟩
  have hss : detLog X θ K p ⊂ detLog X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have hLocEqInr : detLog X θ K p' ⊆ V := by
    obtain ⟨T, hT, hVeqImpl⟩ := hV
    have hHKK : p' ∈ V := (hWV hDim_3).1
    rw [hVeqImpl] at hHKK ⊢
    rintro τ ⟨hXMembership_2, hτ⟩
    exact ⟨hXMembership_2, fun f hf => hτ f (hT hf) (hHKK.2 f hf)⟩
  have hlt := hopt.2.2 _ (hloc hQb K infinitePlaceInProof_44 p' hHconjIdentity).1 hss hLocEqInr
  have hd := (hdefImpl K infinitePlaceInProof_44 p hp).2 (detLog X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (hdefImpl K infinitePlaceInProof_44 p' hHconjIdentity).2 (detLog X θ K p') ⟨hHconjIdentity, fun _ _ h => h⟩ subset_rfl
  have hj := hspImpl p' hDim_3
  omega
