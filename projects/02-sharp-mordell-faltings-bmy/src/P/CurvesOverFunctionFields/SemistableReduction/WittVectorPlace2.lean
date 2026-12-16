import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial
open scoped NNReal Classical

section memPi

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

def wittVectorPlace (n : ℕ) (y : K) : EqnLocallyOpensToBaseData L K :=
  EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl L K => -((n : ℤ) * min 0 (P.valuationIdentity y))

theorem minIdentity_13 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) (n : ℕ) (P : PlaceImpl L K) :
    wittVectorPlace n y P = -((n : ℤ) * min 0 (P.valuationIdentity y)) := by
  unfold wittVectorPlace
  refine EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ ((hC.ratFunc_4 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem placeIff_11 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ pImpl L (wittVectorPlace n y) ↔ ∀ P : PlaceImpl L K, P.oneLeFinrank ((n : ℤ) * min 0 (P.valuationIdentity y)) q := by
  rw [hC.placeCondition L K]
  simp only [minIdentity_13 hC hy, neg_neg]

theorem supportSubsetToFinset_2 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) :
    (evalLePow L y).support ⊆ (hC.ratFunc_4 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hC.ratFunc_4 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem mulIdentity_1125 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (wittVectorPlace n y : EqnLocallyOpensToBaseData L K).asIdealEqP = n * (evalLePow L y).sumMax := by
  have hE : (wittVectorPlace n y : EqnLocallyOpensToBaseData L K).support ⊆ (hC.ratFunc_4 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, minIdentity_13 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (supportSubsetToFinset_2 hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [minIdentity_13 hC hy, valuationIdentityIdentity_4 hC.ratFunc_4 hy]
  rcases le_total (P.valuationIdentity y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem valuationIdentityStrictBound_2 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : PlaceImpl L K, Q.valuationIdentity y < 0 ∧ 1 ≤ (evalLePow L y).sumMax := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := existsFinsuppSingle hC hy
  have hQ' : Q.valuationIdentity y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset _ (supportSubsetToFinset_2 hC hy0) _ (fun _ _ => by simp)]
  have hAevalNePoint : Q ∈ (hC.ratFunc_4 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(evalLePow L y Q)) := by
        rw [valuationIdentityIdentity_4 hC.ratFunc_4 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(evalLePow L y P))) (fun P _ => le_max_left _ _) hAevalNePoint

theorem subGePlace_2 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (PlaceImpl L K)) (hT : ∀ P ∈ T, P.oneLeFinrank 0 y) (h : PlaceImpl L K → K) (hh : ∀ P : PlaceImpl L K, P.oneLeFinrank 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.oneLeFinrank 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : PlaceImpl L K, P.oneLeFinrank ((n : ℤ) * min 0 (P.valuationIdentity y)) f := by
  obtain ⟨Q, hQ, -⟩ := valuationIdentityStrictBound_2 hC hy
  have hLogLePow_11 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.placeCondition_3 L K T Q h (fun _ => 1) hLogLePow_11
  refine ⟨f, (-(Q.valuationIdentity f)).toNat, hf1, fun n hn P => ?_⟩
  have hminImpl : (n : ℤ) * min 0 (P.valuationIdentity y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.valuationIdentity y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.valuationIdentity y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.valuationIdentity f)).toNat ≤ n := hn
      omega
  · by_cases hPdimT : P ∈ T
    · have h1 : P.oneLeFinrank 1 (f - h P) := hf1 P hPdimT
      have h2 : P.oneLeFinrank 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.addValuationWithTop L K P 0 _ _ (P.leTransInProof (by norm_num) h1) (hh P)
      exact P.leTransInProof hminImpl h2
    · exact P.leTransInProof hminImpl (hf2 P hPdimT hPQ)

theorem addIdentity_687 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {a a' : K} (ha : P.oneLeFinrank 0 a) (ha' : P.oneLeFinrank 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ha ha'

theorem mulIdentity_976 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {a : K} (ha : P.oneLeFinrank 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.algebraMapInProof_4 hC.ratFunc c) ha,
    P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]

end memPi

theorem imageMemUnion : ArithmeticCondition_323 := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.oneLeFinrank 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have hMemPi : ∀ (β : S.endInProof) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.oneLeFinrank 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.endInProof) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : PlaceImpl L (S.K i), P.oneLeFinrank ((n : ℤ) * min 0 (P.valuationIdentity (y i))) f := by
    intro β i
    exact subGePlace_2 hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.algebraMapInProof_4 hC.ratFunc _)
  choose f m hf1 hf2 using hMemPi
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * genusImpl L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (pImpl L (wittVectorPlace n (y i))) := fun i => hC.ratFunc_5 L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => pImpl L (wittVectorPlace n (y i)) with hW
  have maximalIdealValuation_2 : ∀ q, q ∈ W ↔ ∀ β : S.endInProof, β.2.oneLeFinrank ((n : ℤ) * min 0 (β.2.valuationIdentity (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (placeIff_11 hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (placeIff_11 hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have hImageEqBy_5 : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.oneLeFinrank 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (maximalIdealValuation_2 q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have hB2 : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, pImpl L (wittVectorPlace n (y i))) :=
    { toFun := fun w i => ⟨w.1 i, (Submodule.mem_pi.1 w.2) i (Set.mem_univ _)⟩
      invFun := fun u => ⟨fun i => (u i).1, Submodule.mem_pi.2 fun i _ => (u i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional L W := LinearEquiv.finiteDimensional e.symm
  let φ : W →ₗ[L] (B → L) :=
    { toFun := fun w β => β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1)
      map_add' := by
        intro w w'
        funext β
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [addIdentity_687 hC _ (hImageEqBy_5 _ w.2 _ (hB1 _ β.2)) (hImageEqBy_5 _ w'.2 _ (hB1 _ β.2)),
          addIdentity_687 hC _ (hImageEqBy_5 _ w.2 _ (hB2 _ β.2)) (hImageEqBy_5 _ w'.2 _ (hB2 _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [mulIdentity_976 hC _ (hImageEqBy_5 _ w.2 _ (hB1 _ β.2)),
          mulIdentity_976 hC _ (hImageEqBy_5 _ w.2 _ (hB2 _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (maximalIdealValuation_2 _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have hvalImpl : ∀ (β : S.endInProof) (γ : S.endInProof), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [hvalImpl β'.1 β'.1 (hB1 _ β'.2), hvalImpl β'.1 (π β'.1) (hB2 _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ hNeInProof
      rw [hvalImpl β.1 β'.1 (hB1 _ β'.2), hvalImpl β.1 (π β'.1) (hB2 _ β'.2),
        if_neg (fun h => hNeInProof (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have hlength : ∀ i, (finrank L (pImpl L (wittVectorPlace n (y i))) : ℤ) =
      n * (evalLePow L (y i)).sumMax + 1 - genusImpl L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := valuationIdentityStrictBound_2 hC (hy i)
    have hg : 2 * genusImpl L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * genusImpl L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * genusImpl L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have hn0Impl : (0 : ℤ) ≤ n := by positivity
    rw [hC.ratFunc_10 L (S.K i) _ (by rw [mulIdentity_1125 hC (hy0 i)]; nlinarith), mulIdentity_1125 hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (evalLePow L (y i)).sumMax + S.n - ∑ i, (genusImpl L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [hlength]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [FintFieldAlgRedData.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(maximalIdealValuation_2 _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (maximalIdealValuation_2 q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end Arithmetic.FunctionFieldCurves.NodalReduction
