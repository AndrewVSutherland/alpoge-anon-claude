module
public import P.SmallPlaneModels.ChartEquations.FinsuppEqAdd
public import P.SmallPlaneModels.ChartEquations.Polynomial

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section Sets
variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {α β : Type*} {Z W : Set α}

private theorem encardBound_20 (s : Finset β) (U : β → Set α) :
    (⋃ l ∈ s, U l).encard ≤ ∑ l ∈ s, (U l).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

include hG

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.encardLePow_2 {j : ℕ} (hZImpl : Z.encard ≤ (G^[i] b : ℕ)) (hij : i ≤ j) :
    Z.encard ≤ (G^[j] b : ℕ) :=
  hZImpl.trans (by exact_mod_cast hG.powLeSize hij le_rfl)

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.encardLePow (hZImpl : Z.encard ≤ (G^[i] b : ℕ)) (hW : W.encard ≤ (G^[i] b : ℕ)) :
    (Z ∪ W).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (Z ∪ W).encard ≤ Z.encard + W.encard := Set.encard_union_le Z W
    _ ≤ ((G^[i] b + G^[i] b : ℕ) : ℕ∞) := by push_cast; exact add_le_add hZImpl hW
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.add_memInProof le_rfl le_rfl

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.insertLePow (a : α) (hZImpl : Z.encard ≤ (G^[i] b : ℕ)) :
    (insert a Z).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (insert a Z).encard ≤ Z.encard + 1 := Set.encard_insert_le Z a
    _ ≤ ((G^[i] b + 1 : ℕ) : ℕ∞) := by push_cast; exact add_le_add hZImpl le_rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.succLeCastSucc le_rfl

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.encardLePow_4 (a : α) : ({a} : Set α).encard ≤ (G^[i + 1] b : ℕ) := by
  rw [Set.encard_singleton]
  exact_mod_cast hG.logBound_2

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.encardLePow_5 [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α)
    (T : Set β) :
    (u '' T).encard ≤ (G^[i] b : ℕ) := by
  calc (u '' T).encard ≤ T.encard := Set.encard_image_le u T
    _ ≤ ENat.card β := Set.encard_le_card
    _ = (Nat.card β : ℕ∞) := ENat.card_eq_coe_natCard β
    _ ≤ (G^[i] b : ℕ) := by exact_mod_cast hG.up hβ le_rfl

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.rangeLeG [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α) :
    (Set.range u).encard ≤ (G^[i] b : ℕ) := by
  rw [← Set.image_univ]
  exact hG.encardLePow_5 hβ u Set.univ

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.encardLeCard [Finite β] (hβ : Nat.card β ≤ G^[i] b) {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l, U l).encard ≤ (G^[i + 1] b : ℕ) := by
  have := Fintype.ofFinite β
  have hsub : (⋃ l, U l) ⊆ ⋃ l ∈ (Finset.univ : Finset β), U l := by simp
  calc (⋃ l, U l).encard ≤ ∑ l ∈ (Finset.univ : Finset β), (U l).encard :=
        (Set.encard_le_encard hsub).trans (encardBound_20 _ U)
    _ ≤ (Finset.univ : Finset β).card • ((G^[i] b : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hU l
    _ = ((Nat.card β * G^[i] b : ℕ) : ℕ∞) := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.mulLeMax hβ le_rfl

theorem _root_.Arithmetic.V.EffectiveForm.ValuationCondition.encardLeCard_2 [Finite β] (hβ : Nat.card β ≤ G^[i] b) (T : Set β)
    {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l ∈ T, U l).encard ≤ (G^[i + 1] b : ℕ) :=
  (Set.encard_le_encard (Set.iUnion₂_subset fun l _ => Set.subset_iUnion U l)).trans (hG.encardLeCard hβ hU)

end Sets

variable {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem ProjectiveVarietiesCondition_2.encardLePow_3 {q : R[X]} (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) :
    (biUnionSupport q).encard ≤ (G^[i + 2] b : ℕ) := by
  have hd : q.natDegree + 1 ≤ G^[i + 1] b := hG.succLeCastSucc (ν.minpolyBound hG hq)
  have hsub : biUnionSupport q ⊆ insert 0 (Set.range fun j : Fin (q.natDegree + 1) => q.coeff j) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ q.natDegree
    · exact Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hk)))
  exact (Set.encard_le_encard hsub).trans
    (hG.insertLePow 0 (hG.rangeLeG (hG.cardLePow_4 hd) _))

theorem ProjectiveVarietiesCondition_2.rangeCoeffLePow {q : R[X][Y]} (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) :
    (rangeCoeff_4 q).encard ≤ (G^[i + 5] b : ℕ) := by
  have hd : q.natDegree + 2 ≤ G^[i + 3] b := by
    have h₁ := hG.succLeCastSucc (hG.succLeCastSucc (ν.starRingEndEqPadicAlgCl.minpolyBound hG hq))
    exact hG.up (by omega) (by omega)
  have hsub : rangeCoeff_4 q ⊆ ⋃ j : Fin (q.natDegree + 2), biUnionSupport (q.coeff j) := by
    rintro _ ⟨⟨k, j⟩, rfl⟩
    by_cases hj : j ≤ q.natDegree
    · exact Set.mem_iUnion.2 ⟨⟨j, by omega⟩, k, rfl⟩
    · refine Set.mem_iUnion.2 ⟨⟨q.natDegree + 1, by omega⟩, 0, ?_⟩
      simp only [coeff_eq_zero_of_natDegree_lt (not_le.1 hj),
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree), coeff_zero]
  have hU : ∀ j : Fin (q.natDegree + 2), (biUnionSupport (q.coeff (j : ℕ))).encard ≤ (G^[i + 3] b : ℕ) :=
    fun j => ν.encardLePow_3 hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hq j)
  exact (Set.encard_le_encard hsub).trans
    (hG.encardLePow_2 (hG.encardLeCard (hG.cardLePow_4 hd) hU) (by omega))

end Arithmetic.CurveReduction
