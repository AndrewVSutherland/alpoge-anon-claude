import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves.Pair.MulEdivSelfLeLtEdivAddOneMulSelfTheory

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (L : IntermediateField k F) [IrreducibleSubmoduleCondition k L] [FiniteDimensional L F]

theorem asIdealIdentity (hL : CardInjectiveSupportMonomialPrimes) (D : EqnLocallyOpensToBaseData k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : EqnLocallyOpensToBaseData k L, 0 ≤ E₀.asIdealEqP ∧
      (∀ P : PlaceImpl k L, ∃ Q : PlaceImpl k F, Q.finitePlaceEqFinrank L = P ∧ 0 < Q.hasDerivAtEqEta L ∧
        D Q < (Q.hasDerivAtEqEta L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.asIdealEqP ≤ D.asIdealEqP := by
  classical
  choose S hSmem hLogIdentity_10 using fun P : PlaceImpl k L => hL.ratFunc_26 k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have hminImpl : ∀ P : PlaceImpl k L, ∃ Q ∈ S P, 0 < Q.hasDerivAtEqEta L ∧
      ∀ Q' ∈ S P, 0 < Q'.hasDerivAtEqEta L → D Q / (Q.hasDerivAtEqEta L : ℤ) ≤ D Q' / (Q'.hasDerivAtEqEta L : ℤ) := by
    intro P
    have hNeInProof : ((S P).filter fun Q => 0 < Q.hasDerivAtEqEta L).Nonempty := by
      obtain ⟨Q, hQ, hAevalGtElim⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.hasDerivAtEqEta L) (by rw [hLogIdentity_10 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero hAevalGtElim⟩⟩
    obtain ⟨Q, hQ, hExistsMinImage_5⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.hasDerivAtEqEta L : ℤ)) hNeInProof
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => hExistsMinImage_5 Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose matrixInProof_56 matrixInProof_1002 matrixInProof_999 matrixInProof_1003 using hminImpl
  set φ : PlaceImpl k L → ℤ := fun P => D (matrixInProof_56 P) / ((matrixInProof_56 P).hasDerivAtEqEta L : ℤ) with hφ
  have hEdivNonnegIdentity_2 : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have hValuationEqBy_24 : ∀ Q : PlaceImpl k F, (Q.hasDerivAtEqEta L : ℤ) * φ (Q.finitePlaceEqFinrank L) ≤ D Q := by
    intro Q
    have hAddLeS : Q ∈ S (Q.finitePlaceEqFinrank L) := (hSmem _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.hasDerivAtEqEta L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.hasDerivAtEqEta L : ℤ) * φ (Q.finitePlaceEqFinrank L) ≤ (Q.hasDerivAtEqEta L : ℤ) * (D Q / (Q.hasDerivAtEqEta L : ℤ)) :=
            mul_le_mul_of_nonneg_left (matrixInProof_1003 _ Q hAddLeS h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (PlaceImpl k L) := D.support.image fun Q => Q.finitePlaceEqFinrank L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (matrixInProof_56 P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨matrixInProof_56 P, Finsupp.mem_support_iff.mpr hQ, (hSmem P (matrixInProof_56 P)).mpr (matrixInProof_1002 P)⟩
  have hdegImpl : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.onFinset B φ hsupp : EqnLocallyOpensToBaseData k L) = ∑ P ∈ B, φ P := by
    unfold EqnLocallyOpensToBaseData.asIdealEqP
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [hdegImpl]
    exact Finset.sum_nonneg fun P _ => hEdivNonnegIdentity_2 P
  · intro P
    refine ⟨matrixInProof_56 P, (hSmem P (matrixInProof_56 P)).mpr (matrixInProof_1002 P), matrixInProof_999 P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast matrixInProof_999 P)
  · rw [hdegImpl, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.hasDerivAtEqEta L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← hLogIdentity_10 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.finitePlaceEqFinrank L = P := (hSmem P Q).mpr hQ
          exact hb ▸ hValuationEqBy_24 Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.finitePlaceEqFinrank L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (hSmem P Q).mp hQ.2
          · intro Q hAddLeS hNatDegreeEqLeAntisymm
            by_contra h
            exact hNatDegreeEqLeAntisymm (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (hSmem P Q).mpr hAddLeS⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.asIdealEqP := rfl

theorem finrankBound_66 (hL : CardInjectiveSupportMonomialPrimes) (D : EqnLocallyOpensToBaseData k F) (E₀ : EqnLocallyOpensToBaseData k L)
    (hE : ∀ P : PlaceImpl k L, ∃ Q : PlaceImpl k F, Q.finitePlaceEqFinrank L = P ∧ 0 < Q.hasDerivAtEqEta L ∧
      D Q < (Q.hasDerivAtEqEta L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (hVMemL : ∀ v ∈ V, v ∈ L) (hVD : V ≤ pImpl k D) :
    finrank k V ≤ finrank k (pImpl k E₀) := by
  have hmem : ∀ v (hvImpl : v ∈ V), (⟨v, hVMemL v hvImpl⟩ : L) ∈ pImpl k E₀ := by
    intro v hvImpl
    rw [hL.placeCondition k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, hQPos, conjInProof_4⟩ := hE P
    have hvne : (⟨v, hVMemL v hvImpl⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have hordImpl := hL.ratFunc_28 k L F Q _ hvne
    have rationalInProof_3 := (hL.placeCondition k F D v).mp (hVD hvImpl) Q
    rw [PlaceImpl.valuationIdentityIff _ h0] at rationalInProof_3
    change Q.valuationIdentity v = _ at hordImpl
    rw [hQP] at hordImpl
    refine Or.inr ?_
    have hlt : (Q.hasDerivAtEqEta L : ℤ) * (-(E₀ P) - 1) < (Q.hasDerivAtEqEta L : ℤ) * P.valuationIdentity ⟨v, hVMemL v hvImpl⟩ := by
      rw [← hordImpl]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.ratFunc_5 k L E₀
  let f : V →ₗ[k] pImpl k E₀ :=
    { toFun := fun v => ⟨⟨v.1, hVMemL v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : pImpl k E₀ => ((x : L) : F)) h)

end Arithmetic.FunctionFieldCurves.Pair.MulEdivSelfLeLtEdivAddOneMulSelfTheory
