module

public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Dual Set IntermediateField AlgebraicIndependent

namespace EncardUnionAddEncardInterSubsetTheory

section Matroid

variable {α : Type*} {M : Matroid α}

theorem indepDisjoint_2 {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (hZImpl : M.Indep Z)
    (hZSubsetClosure : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact hZImpl.encard_le_eRk_of_subset hZSubsetClosure
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have hinterImpl : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp hinterImpl)

theorem indepDisjoint {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have hIndepEqAlgebraicIndependent : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, hJImpl, disjointInProof_22⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground hIndepEqAlgebraicIndependent.subset_ground)
  have hJU : J.encard ≤ U.encard := by
    rw [hJImpl.encard_eq_eRk, ← hIndepEqAlgebraicIndependent.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U hIndepEqAlgebraicIndependent.subset_ground))
  have hFiniteRangeIdentity_2 : J.Finite := encard_lt_top_iff.mp (hJU.trans_lt hU.encard_lt_top)
  have zeroRe : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have hspanImpl : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((hJImpl.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset hJImpl.indep.subset_ground zeroRe)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := indepDisjoint_2 hFiniteRangeIdentity_2 hT hUT hspanImpl
    (by rw [encard_union_eq hd]; exact add_le_add_left hJU _)
  exact ⟨hind.subset (union_subset_union_left T disjointInProof_22), hdis.mono_left disjointInProof_22, hFiniteRangeIdentity_2.subset disjointInProof_22⟩

end Matroid

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem sSubsetMatroid (s : Set ℂ) : s ⊆ (matroid AlgebraicClosureCarrier ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem algebraicIndependentIffIsAlgebraic {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid AlgebraicClosureCarrier ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem algebraicIndependent_39 {B : IntermediateField AlgebraicClosureCarrier ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid AlgebraicClosureCarrier ℂ).closure S) (h : (matroid AlgebraicClosureCarrier ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent AlgebraicClosureCarrier (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin AlgebraicClosureCarrier S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin AlgebraicClosureCarrier S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin AlgebraicClosureCarrier S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin AlgebraicClosureCarrier S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end EncardUnionAddEncardInterSubsetTheory

open EncardUnionAddEncardInterSubsetTheory in
public theorem injectiveInjective_3 : IntermediateFieldAlgebraicCondition_2 := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid AlgebraicClosureCarrier ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid AlgebraicClosureCarrier ℂ).exists_isBasis (B : Set ℂ) (sSubsetMatroid _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid AlgebraicClosureCarrier ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun hBuImpl J' x hx hxt => ?_, fun hB subsetGround => ?_⟩
  · have hSU : S ⊆ (matroid AlgebraicClosureCarrier ℂ).closure (range u) := fun s hs =>
      algebraicIndependentIffIsAlgebraic.mpr (hBuImpl s (hSB hs))
    obtain ⟨hHSfin, hST, hSfinImpl⟩ :=
      indepDisjoint (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have hNormLeT : range x ⊆ (matroid AlgebraicClosureCarrier ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact algebraicIndependentIffIsAlgebraic.mpr (hxt j)
    obtain ⟨hBallMembership_5, hIndepDisjointFiniteRange, -⟩ := indepDisjoint (finite_range t) hSfinImpl
      (by rwa [union_comm]) hST.symm hx.to_subtype_range hNormLeT
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (algebraicIndependent_39 hSB hBS (union_comm S _ ▸ hBallMembership_5) hIndepDisjointFiniteRange.symm)
  · have hRootsIdentity : S.encard ≤ Fintype.card I := by
      by_contra hlt
      have hle : ((Fintype.card (Option I) : ℕ) : ℕ∞) ≤ S.encard := by
        rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.mp hlt)
      obtain ⟨s, hsS, hs⟩ := exists_subset_encard_eq hle
      have hsfin : s.Finite := finite_of_encard_eq_coe hs
      have : Finite s := hsfin.to_subtype
      have hcard : Nat.card (Option I) = Nat.card s := by
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact_mod_cast (hs ▸ hsfin.cast_ncard_eq).symm
      obtain ⟨e⟩ := Finite.card_eq.mp hcard
      exact hB (fun o => ⟨e o, hSB (hsS (e o).2)⟩) (AlgebraicIndependent.of_comp B.val
        ((matroid_indep_iff.mp (hS.indep.subset hsS)).comp e e.injective))
    have hSfinImpl : S.Finite := finite_of_encard_le_coe hRootsIdentity
    have hspanImpl : range u ∪ range t ⊆ (matroid AlgebraicClosureCarrier ℂ).closure (S ∪ range t) := by
      obtain ⟨A, hMvPolynomialIdentity_6, hSubsetGround⟩ :=
        matroid_isFlat_iff.mp ((matroid AlgebraicClosureCarrier ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, hMvPolynomialIdentity_6]
          exact (matroid AlgebraicClosureCarrier ℂ).subset_closure _ (sSubsetMatroid _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, hMvPolynomialIdentity_6]
          exact (matroid AlgebraicClosureCarrier ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply hSubsetGround
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (subsetGround i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid AlgebraicClosureCarrier ℂ).subset_closure _ (sSubsetMatroid _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := indepDisjoint_2 hSfinImpl (finite_range t) hUT hspanImpl (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left hRootsIdentity _)
    exact (algebraicIndependent_subtype_range ht).mp (algebraicIndependent_39 hSB hBS hind hdis)

end Arithmetic.AbelianHeights.RelativeForm
