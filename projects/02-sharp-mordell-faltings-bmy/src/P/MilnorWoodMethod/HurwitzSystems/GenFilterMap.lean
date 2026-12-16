import P.MilnorWoodMethod.HurwitzSystems.OrderAndNormalFormInputs

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem genEqOrder {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.DualNumberInProof n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem genIdentity_3 {n : ℕ} (i : Fin n) (l : List (Fin n)) : matrixNeNatAbs (i :: l) = gen i * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

private def orderDualNumber_6 {m n : ℕ} (f : Fin m → Order.DualNumberInProof n) (hf : ∀ i, f i * f i = 1) :
    Order.DualNumberInProof m →* Order.DualNumberInProof n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem genIdentity_39 {m n : ℕ} (f : Fin m → Order.DualNumberInProof n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : orderDualNumber_6 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem genIdentity_35 {m n : ℕ} (φ : Order.DualNumberInProof m →* Order.DualNumberInProof n) (l : List (Fin m)) :
    φ (matrixNeNatAbs l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons p l ih => rw [genIdentity_3, map_mul, ih]; simp

private theorem powIdentity_17 {n : ℕ} (hnfImpl : MvPolynomialHouseExpHouseData) (g : Order.DualNumberInProof n) : ∃ l, matrixNeNatAbs l = g :=
  ((hnfImpl n g).exists).imp fun _ h => h.2

private theorem oneIdentity_253 {e : Sym2 V} (he : e.IsDiag) : TranspositionSystems.matrixGeneralLinearGroup e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [TranspositionSystems.matrixGeneralLinearGroup]

private noncomputable def orderDualNumber_5 (j : Fin d ↪o Fin D) (p : Fin D) : Order.DualNumberInProof d :=
  ((partialInv j p).map gen).getD 1

private theorem mulEqOne_106 (j : Fin d ↪o Fin D) (p : Fin D) : orderDualNumber_5 j p * orderDualNumber_5 j p = 1 := by
  unfold orderDualNumber_5
  cases partialInv j p <;> simp [genEqOrder]

private theorem prodEqFilterMap (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (orderDualNumber_5 j)).prod = matrixNeNatAbs (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold orderDualNumber_5
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, genIdentity_3]; simp

private theorem filterMapIdentity (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : StrictDerivationCondition j ε ε') (l : List (Fin D)) (v : V) :
    cardEqPos ε v (l.filterMap (partialInv j)) =
      ((cardEqPos ε' v l).1, (cardEqPos ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [cardEqPos]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have hLeast := oneIdentity_253 (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases hvImpl : v ∈ ε' p <;> simp [cardEqPos, hvImpl, hLeast, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases hvImpl : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ hvImpl
        simp [cardEqPos, hvImpl, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ hvImpl
        simp [cardEqPos, hvImpl, hv', ih]

private theorem nilConsEq_12 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : StrictDerivationCondition j ε ε') (l : List (Fin d)) (v : V) :
    cardEqPos ε' v (l.map j) = ((cardEqPos ε v l).1, (cardEqPos ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [cardEqPos]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases hvImpl : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ hvImpl
      simp [cardEqPos, hvImpl, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ hvImpl
      simp [cardEqPos, hvImpl, hv', ih]

private theorem finRangeIdentity_5 (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
    ((List.finRange D).filter (· ∈ S)).filterMap (partialInv j) =
      (List.finRange d).filter (· ∈ ({i | j i ∈ S} : Finset (Fin d))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.Pairwise.filterMap _ ?_ ((List.pairwise_lt_finRange D).filter _)
    intro p q hpq i hi i' hi'
    rw [← (j.injective.isPartialInv _ _).1 hi, ← (j.injective.isPartialInv _ _).1 hi'] at hpq
    exact j.lt_iff_lt.1 hpq
  · exact (List.pairwise_lt_finRange d).filter _
  · intro i
    simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, hpi⟩
      exact (j.injective.isPartialInv _ _).1 hpi ▸ hp
    · intro hi
      exact ⟨j i, hi, partialInv_left j.injective i⟩

theorem genFilterMap : CMFieldPropertiesCondition_3 := by
  intro uniformMordellCountSharpEqRoot d D V _ _ j ε ε' h
  let π := orderDualNumber_6 (orderDualNumber_5 j) (mulEqOne_106 j)
  let σ := orderDualNumber_6 (fun i => gen (j i)) fun i => genEqOrder (j i)
  have hπ : ∀ l, π (matrixNeNatAbs l) = matrixNeNatAbs (l.filterMap (partialInv j)) := by
    intro l
    rw [genIdentity_35, ← prodEqFilterMap]
    simp only [π, genIdentity_39]
  have hσ : ∀ l, σ (matrixNeNatAbs l) = matrixNeNatAbs (l.map j) := by
    intro l
    rw [genIdentity_35]
    simp only [σ, genIdentity_39, matrixNeNatAbs, List.map_map]
    rfl
  have hw := uniformMordellCountSharpEqRoot.arithmeticCondition_4 (d := d) V ε
  have hw' := uniformMordellCountSharpEqRoot.arithmeticCondition_4 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, genIdentity_39, orderDualNumber_5, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, genIdentity_39]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, genIdentity_39, orderDualNumber_5, hn, Option.map_none, Option.getD_none]
  · rw [cardLeAdd, cardLeAdd, hπ, finRangeIdentity_5]
  · obtain ⟨l, rfl⟩ := powIdentity_17 uniformMordellCountSharpEqRoot.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      filterMapIdentity j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := powIdentity_17 uniformMordellCountSharpEqRoot.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      nilConsEq_12 j ε ε' h]
    exact ⟨rfl, rfl⟩

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
