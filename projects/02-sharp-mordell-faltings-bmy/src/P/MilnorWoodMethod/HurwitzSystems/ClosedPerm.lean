import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData
import P.MilnorWoodMethod.HurwitzSystems.CardQuotient
import P.MilnorWoodMethod.HurwitzSystems.RangeEqMinimalPeriod

open Equiv Equiv.Perm Function

namespace Arithmetic.MilnorWood.TranspositionSystems
open _root_.Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.NotIsPeriodicPtOfPosOfLtMinimalTheory
  Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.RelOfPairwiseConsIsChainTheory

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem mulIdentity_121 (v : V) (g h : Order.DualNumberInProof (d + 2)) : subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem mulEqAdd_8 (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem vIdentity_8 (v : V) : subalgebraMatrixInl ε v 1 = v := (hW d V ε v).2.1

private theorem oneIdentity_38 (v : V) : endInProof_2 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem genIdentity_20 (v : V) (i : Fin (d + 2)) : subalgebraMatrixInl ε v (gen i) = matrixGeneralLinearGroup (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem genIdentity_21 (v : V) (i : Fin (d + 2)) : endInProof_2 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def permInProof_3 (g : Order.DualNumberInProof (d + 2)) : Perm V where
  toFun v := subalgebraMatrixInl ε v g
  invFun v := subalgebraMatrixInl ε v g⁻¹
  left_inv v := by
    change subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) g⁻¹ = v
    rw [← mulIdentity_121 hW, mul_inv_cancel, vIdentity_8 hW]
  right_inv v := by
    change subalgebraMatrixInl ε (subalgebraMatrixInl ε v g⁻¹) g = v
    rw [← mulIdentity_121 hW, inv_mul_cancel, vIdentity_8 hW]

private theorem permIdentity_2 (g : Order.DualNumberInProof (d + 2)) (v : V) : permInProof_3 hW ε g v = subalgebraMatrixInl ε v g := rfl

private theorem mulIdentity_1184 (S : Finset (Fin (d + 2))) (ρ : V → Order.DualNumberInProof (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, endInProof_2 ε v (gen i) = (ρ v)⁻¹ * ρ (subalgebraMatrixInl ε v (gen i))) :
    ∀ g ∈ intermediateFieldGt S, ∀ v, endInProof_2 ε v g = (ρ v)⁻¹ * ρ (subalgebraMatrixInl ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [oneIdentity_38 hW, vIdentity_8 hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [mulEqAdd_8 hW, mulIdentity_121 hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : subalgebraMatrixInl ε (subalgebraMatrixInl ε v x⁻¹) x = v := by rw [← mulIdentity_121 hW, inv_mul_cancel, vIdentity_8 hW]
    have h2 := mulEqAdd_8 hW ε v x⁻¹ x
    rw [inv_mul_cancel, oneIdentity_38 hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem genEqOrder {n : ℕ} (i : Fin n) : (gen i : Order.DualNumberInProof n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem genIdentity_10 {n : ℕ} (i : Fin n) : (gen i : Order.DualNumberInProof n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (genEqOrder i)

private theorem swapIdentity_11 {V : Type} [DecidableEq V] (x y : V) : matrixGeneralLinearGroup s(x, y) = swap x y := rfl

private theorem unfoldSubgroupMem_3 {n : ℕ} (S : Finset (Fin n)) : cardLeAdd S ∈ intermediateFieldGt S := by
  unfold cardLeAdd matrixNeNatAbs intermediateFieldGt
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem emptyEqOne {n : ℕ} : cardLeAdd (∅ : Finset (Fin n)) = 1 := by
  simp [cardLeAdd, matrixNeNatAbs]

private theorem insertEqGen {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    cardLeAdd (insert a S) = cardLeAdd S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [cardLeAdd, hl, matrixNeNatAbs, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V)

private def ValuationCondition (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.DualNumberInProof (d + 2), ∀ i ∈ S, ∀ v, endInProof_2 ε v (gen i) = (ρ v)⁻¹ * ρ (subalgebraMatrixInl ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (permInProof_3 hW ε (cardLeAdd S)).SameCycle v (subalgebraMatrixInl ε v (gen i))

private theorem cardQuotEqCardQuotient (S : Finset (Fin (d + 2))) : cardQuotInProof_2 ε S = cardQuotient (permInProof_3 hW ε (cardLeAdd S)) := by
  unfold cardQuotInProof_2
  exact cardEqCardQuotient (permInProof_3 hW ε (cardLeAdd S))

private theorem permEqSwap (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : permInProof_3 hW ε (cardLeAdd (insert a S)) = swap x y * permInProof_3 hW ε (cardLeAdd S) := by
  ext v
  rw [Perm.mul_apply, permIdentity_2, permIdentity_2, insertEqGen a S h, mulIdentity_121 hW, genIdentity_20 hW, hxy,
    swapIdentity_11]

private theorem closedInProof_34 (S : Finset (Fin (d + 2))) (hG : ValuationCondition hW ε S) (v : V) : ClosedImpl ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : cardLeAdd S ^ (Fintype.card V).factorial ∈ intermediateFieldGt S := Subgroup.pow_mem _ (unfoldSubgroupMem_3 S) _
  rw [mulIdentity_1184 hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (cardLeAdd S)).2.2.2.2.1, inv_mul_cancel]

private theorem cardCardQuot (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + cardQuotInProof_2 ε S ∧ (S.card + cardQuotInProof_2 ε S = Fintype.card V → ValuationCondition hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : permInProof_3 hW ε (cardLeAdd ∅) = 1 := by
      ext v
      rw [permIdentity_2, emptyEqOne, vIdentity_8 hW, Perm.one_apply]
    rw [cardQuotEqCardQuotient hW, h1, cardQuotientEqCard]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have hNeInProof : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := permEqSwap hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, cardQuotEqCardQuotient hW, hP]
    rw [cardQuotEqCardQuotient hW] at ih
    set τ := permInProof_3 hW ε (cardLeAdd S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := cardQuotientIdentity (notSameCycleSwap hNeInProof h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := cardQuotientIdentity h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, subalgebraMatrixInl ε v (gen a) = swap x y v := fun v => by rw [genIdentity_20 hW, hxy', swapIdentity_11]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [genIdentity_21 hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, genIdentity_10]
          · have hvImpl : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right hvImpl, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (subalgebraMatrixInl ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact sameCycleSwap_2 h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (sameCycleSwap_2 h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact sameCycleSwap h (hcomp i hi v)

end Induction

theorem closedPerm : ArithmeticCondition_351 := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact closedInProof_34 hW ε S ((cardCardQuot hW ε hε S).2 h)
  · intro hclImpl
    set σ := permInProof_3 hW ε (cardLeAdd S) with hσ
    have key := sumEqCardQuotient σ
      (fun v => ((existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := rangeEqMinimalPeriod hN hB hW hC ε hε S v (hclImpl v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => subalgebraMatrixInl ε w (cardLeAdd S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [cardQuotEqCardQuotient hW, ← hσ]
    have hsum' : ∑ v : V, ((existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end Arithmetic.MilnorWood.TranspositionSystems
