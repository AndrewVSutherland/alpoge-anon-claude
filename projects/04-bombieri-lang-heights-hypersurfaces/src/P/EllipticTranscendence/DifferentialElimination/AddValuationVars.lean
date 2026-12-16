import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition
import P.EllipticTranscendence.IsogenyEstimates.UnfoldIsSeparable
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.Bound
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

open MvPolynomial

noncomputable section

variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem differentialEqAevalAeval {R : Type*} [CommSemiring R] [Algebra R FractionRingMvPolynomialCarrier] (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hd : ∀ r : R, d (algebraMap R FractionRingMvPolynomialCarrier r) = 0) (η : Fin 10 → FractionRingMvPolynomialCarrier) (G : MvPolynomial (Fin 10) R) :
    d (aeval η G) = ∑ j, aeval η (pderiv j G) * d (η j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ j, aeval η (pderiv j (p * X n)) * d (η j) =
        η n * (aeval η (pderiv j p) * d (η j)) + aeval η p * (if n = j then d (η j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hp, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem algebraMapEqZero_42 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (r : ℤ) : d (algebraMap ℤ FractionRingMvPolynomialCarrier r) = 0 := by
  rw [eq_intCast]; exact d.map_intCast r

theorem pderivSubsetVars_3 {R : Type*} [CommSemiring R] (k : Fin 10) (p : MvPolynomial (Fin 10) R) :
    (pderiv k p).vars ⊆ p.vars := by
  classical
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨β, hβ, hAddValuation_25⟩ := hi
  refine ⟨β + Finsupp.single k 1, ?_, ?_⟩
  · rw [mem_support_iff, coeff_pderiv] at hβ
    rw [mem_support_iff]
    intro h0; exact hβ (by rw [h0, zero_mul])
  · rw [Finsupp.mem_support_iff] at hAddValuation_25 ⊢
    rw [Finsupp.add_apply]; omega

theorem aevalIdentity_64 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (k : Fin 10) (hk : k.val < z)
    (hd : DetIdentityCondition z η d k) (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ univFilter_4 z) :
    d (aeval η p) = aeval η (pderiv k p) := by
  classical
  rw [differentialEqAevalAeval d (algebraMapEqZero_42 d) η p, Finset.sum_eq_single k]
  · rw [hd k hk, if_pos rfl, mul_one]
  · intro j _ hjk
    by_cases hj : j ∈ p.vars
    · have iooCarrier_5 : j.val < z := by
        have := hp hj; simp only [univFilter_4, Finset.mem_filter] at this; exact this.2
      rw [hd j iooCarrier_5, if_neg hjk, mul_zero]
    · rw [pderiv_eq_zero_of_notMem_vars hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem dIdentity_21 (z δ : ℕ) {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η) (i : Fin 10)
    (d d' : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (hd : DetIdentityCondition z η d i) (hd' : DetIdentityCondition z η d' i) : d = d' := by
  obtain ⟨-, -, -, -, hfin, -, -⟩ := hG
  haveI := hfin
  haveI : Algebra.IsSeparable (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI := Algebra.FormallyEtale.of_isSeparable (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier
  apply IsogenyEstimates.G.FiniteZmultiplesMapZmultiplesTheory.derivationToFunEq ℚ (intermediateFieldInProof_28 z η) FractionRingMvPolynomialCarrier d d'
  rintro ⟨a, ha⟩
  show d a = d' a
  have ha' : a ∈ IntermediateField.adjoin ℚ (η '' relInProof_2 z) := ha
  clear ha
  induction ha' using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hd j hj, hd' j hj]
  | algebraMap x => exact (d.map_algebraMap x).trans (d'.map_algebraMap x).symm
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

omit [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] in
theorem rangeIdentity_286 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) :
    Set.range (fun i : {i : Fin 10 // i.val < z} => η i.1) = η '' relInProof_2 z := by
  ext x; simp [relInProof_2]

theorem algebraMapEqZero_41 (D : Derivation ℤ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (q : ℚ) : D (algebraMap ℚ FractionRingMvPolynomialCarrier q) = 0 := by
  have hden : ((q.den : ℕ) : FractionRingMvPolynomialCarrier) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℕ) : FractionRingMvPolynomialCarrier) * algebraMap ℚ FractionRingMvPolynomialCarrier q = ((q.num : ℤ) : FractionRingMvPolynomialCarrier) := by
    rw [eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hden]
  have h2 := congrArg D h1
  rw [Derivation.leibniz, D.map_natCast, smul_zero, add_zero, D.map_intCast, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hden

def derivationInProof (D : Derivation ℤ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q x => by
        rw [Algebra.smul_def, D.leibniz, algebraMapEqZero_41 D q, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => D.leibniz a b)

theorem derivationIdentity_104 (D : Derivation ℤ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (x : FractionRingMvPolynomialCarrier) : derivationInProof D x = D x := rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem existsDerivation_28 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η) (i : Fin 10)
    (hi : i.val < z) : ∃ d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier, DetIdentityCondition z η d i := by
  classical
  obtain ⟨-, hind, -, -, hfin, -, -⟩ := hG
  let ι := {i : Fin 10 // i.val < z}
  let x : ι → FractionRingMvPolynomialCarrier := fun i => η i.1
  let ValuationSubringOverCondition := Algebra.adjoin ℚ (Set.range x)
  let subringInProof_43 := IntermediateField.adjoin ℚ (Set.range x)
  have hfin' : FiniteDimensional subringInProof_43 FractionRingMvPolynomialCarrier := by
    show FiniteDimensional (IntermediateField.adjoin ℚ (Set.range x)) FractionRingMvPolynomialCarrier
    rw [rangeIdentity_286]; exact hfin
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] ValuationSubringOverCondition := hind.aevalEquiv
  let elimCard : Derivation ℚ ValuationSubringOverCondition ValuationSubringOverCondition :=
    Derivation.mk' (e.toLinearMap ∘ₗ (pderiv ⟨i, hi⟩ : Derivation ℚ _ _).toLinearMap ∘ₗ
        e.symm.toLinearMap) (fun a b => by
      show e (pderiv ⟨i, hi⟩ (e.symm (a * b))) =
        a • e (pderiv ⟨i, hi⟩ (e.symm b)) + b • e (pderiv ⟨i, hi⟩ (e.symm a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul])
  obtain ⟨D1, hD1, -⟩ := IsogenyEstimates.G.unfoldFormallyEtale ℤ ValuationSubringOverCondition subringInProof_43 (nonZeroDivisors ValuationSubringOverCondition) (elimCard.restrictScalars ℤ)
  obtain ⟨MatrixIntermediateFieldCondition_2, frameInProof_9, -⟩ := IsogenyEstimates.G.unfoldIsSeparable ℤ subringInProof_43 FractionRingMvPolynomialCarrier D1
  refine ⟨derivationInProof MatrixIntermediateFieldCondition_2, fun j hj => ?_⟩
  rw [derivationIdentity_104]
  have hAlgebraMapIdentity_111 : η j = algebraMap subringInProof_43 FractionRingMvPolynomialCarrier (algebraMap ValuationSubringOverCondition subringInProof_43 (e (X ⟨j, hj⟩))) := by
    show η j = ((e (X ⟨j, hj⟩) : ValuationSubringOverCondition) : FractionRingMvPolynomialCarrier)
    rw [AlgebraicIndependent.aevalEquiv_apply_coe, aeval_X]
  rw [hAlgebraMapIdentity_111, frameInProof_9, hD1]
  have h2 : (elimCard.restrictScalars ℤ) (e (X ⟨j, hj⟩)) = e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) := by
    show e (pderiv ⟨i, hi⟩ (e.symm (e _))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2]
  show ((e (pderiv ⟨i, hi⟩ (X ⟨j, hj⟩)) : ValuationSubringOverCondition) : FractionRingMvPolynomialCarrier) = _
  rw [AlgebraicIndependent.aevalEquiv_apply_coe, pderiv_X, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp
  · have : (⟨j, hj⟩ : ι) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
    simp [this, hji]

end

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E

theorem existsDerivationHd : CharZeroMvPolynomialCondition_25 := by
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ ξ m η hG i hi
  obtain ⟨d, hd⟩ := CountPosIffAevalEquivApplyCoeTheory.existsDerivation_28 z δ ξ m η hG i hi
  exact ⟨d, hd, fun d' hd' => CountPosIffAevalEquivApplyCoeTheory.dIdentity_21 z δ ξ m η hG i d' d hd' hd⟩

end IsogenyEstimates.E

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

open MvPolynomial

noncomputable section

variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

abbrev mvPolynomialInProof_5 (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℚ := map (algebraMap ℤ ℚ) p

theorem aevalIdentity_633 (η : Fin 10 → FractionRingMvPolynomialCarrier) (p : MvPolynomial (Fin 10) ℤ) : aeval η (mvPolynomialInProof_5 p) = aeval η p :=
  aeval_map_algebraMap ℚ η p

theorem mvPolynomialEqTotalDegree_4 (p : MvPolynomial (Fin 10) ℤ) : (mvPolynomialInProof_5 p).totalDegree = p.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective p (algebraMap ℤ ℚ).injective_int]

theorem pderivLeTotalDegree_6 {R : Type} [CommSemiring R] (i : Fin 10) (f : MvPolynomial (Fin 10) R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : R)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_monomial_le _ _).trans
    ((IsogenyEstimates.G.MaxSynthPendingDepthMemZmultiplesTheory.sumBound_108 m (Finsupp.single i 1)).trans (le_totalDegree hm))

def PpImpl (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (S : Finset (Fin 10)) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ S, pderiv j (m j)

theorem mulIdentity_1459 (m : Fin 10 → MvPolynomial (Fin 10) ℤ) {S T : Finset (Fin 10)} (h : S ⊆ T) :
    PpImpl m T = PpImpl m (T \ S) * PpImpl m S := by
  classical
  unfold PpImpl; rw [Finset.prod_sdiff h]

theorem totalDegreeLeCard_5 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : ConstVarSaturationData z δ m)
    (S : Finset (Fin 10)) (hS : S ⊆ univFilter_8 z) : (PpImpl m S).totalDegree ≤ δ * S.card := by
  unfold PpImpl
  refine (totalDegree_finset_prod _ _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  have hz : z ≤ j.val := by
    have := hS hj; simp only [univFilter_8, Finset.mem_filter] at this; exact this.2
  exact (pderivLeTotalDegree_6 j (m j)).trans (hT j hz).2.1

theorem aevalEqUniv_3 (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (η : Fin 10 → FractionRingMvPolynomialCarrier) (j : Fin 10)
    (p : MvPolynomial (Fin 10) ℤ) (hp : p.vars ⊆ finitePlaceEqFinrank j) (h0 : aeval η p = 0) :
    aeval η (pderiv j p) * d (η j) =
      -∑ k ∈ Finset.univ.filter (· < j), aeval η (pderiv k p) * d (η k) := by
  classical
  have h := differentialEqAevalAeval d (algebraMapEqZero_42 d) η p
  rw [h0, d.map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)] at h
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ k < j), aeval η (pderiv k p) * d (η k) =
      aeval η (pderiv j p) * d (η j) := by
    refine Finset.sum_eq_single_of_mem j (by simp) fun k hk hkj => ?_
    have hjk : j < k := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      exact lt_of_le_of_ne hk (Ne.symm hkj)
    have hkv : k ∉ p.vars := fun hkv => by
      have := hp hkv; simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact absurd this (not_le.mpr hjk)
    rw [pderiv_eq_zero_of_notMem_vars hkv, map_zero, zero_mul]
  rw [h2] at h
  linear_combination -h

theorem mvPolynomialEqAeval_43 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier)
    (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (i : Fin 10) (hT : ConstVarSaturationData z δ m)
    (hm : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) (hd : DetIdentityCondition z η d i) :
    ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((univFilter_8 z).filter (· ≤ j)).card ∧
      aeval η (PpImpl m ((univFilter_8 z).filter (· ≤ j))) * d (η j) = aeval η G := by
  classical
  have key : ∀ n, ∀ j : Fin 10, j.val = n → ∃ G : MvPolynomial (Fin 10) ℚ,
      G.totalDegree ≤ δ * ((univFilter_8 z).filter (· ≤ j)).card ∧
      aeval η (PpImpl m ((univFilter_8 z).filter (· ≤ j))) * d (η j) = aeval η G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hjn
    by_cases iooCarrier_5 : j.val < z
    · have hS : (univFilter_8 z).filter (· ≤ j) = ∅ := by
        ext k
        simp only [univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_le]
        intro hk
        by_contra hkj
        push_neg at hkj
        have : k.val ≤ j.val := hkj
        omega
      refine ⟨C (if j = i then 1 else 0), by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
      rw [hS, PpImpl, Finset.prod_empty, map_one, one_mul, hd j iooCarrier_5, aeval_C]
      split_ifs <;> simp
    · push_neg at iooCarrier_5
      set T := (univFilter_8 z).filter (· < j) with hTdef
      have hjT : j ∉ T := by simp [T]
      have hMvPolynomialIdentity_18 : (univFilter_8 z).filter (· ≤ j) = insert j T := by
        ext k
        simp only [T, univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hk1Impl, hk2Impl⟩
          rcases lt_or_eq_of_le hk2Impl with h | h
          · exact Or.inr ⟨hk1Impl, h⟩
          · exact Or.inl h
        · rintro (h | ⟨hk1Impl, hk2Impl⟩)
          · subst h; exact ⟨iooCarrier_5, le_refl _⟩
          · exact ⟨hk1Impl, le_of_lt hk2Impl⟩
      have hsub : ∀ k : Fin 10, k < j → (univFilter_8 z).filter (· ≤ k) ⊆ T := by
        intro k hkj x hx
        simp only [T, univFilter_8, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 hkj⟩
      have hIH : ∀ k : Fin 10, k < j → ∃ G : MvPolynomial (Fin 10) ℚ,
          G.totalDegree ≤ δ * ((univFilter_8 z).filter (· ≤ k)).card ∧
          aeval η (PpImpl m ((univFilter_8 z).filter (· ≤ k))) * d (η k) = aeval η G :=
        fun k hk => ih k.val (by rw [← hjn]; exact hk) k rfl
      choose! matrixInProof_61 hAddIdentity_141 matrixInProof_1006 using hIH
      have hrel := aevalEqUniv_3 d η j (m j) (hT j iooCarrier_5).1.1.1 (hm j iooCarrier_5)
      refine ⟨-∑ k ∈ Finset.univ.filter (· < j),
        mvPolynomialInProof_5 (pderiv k (m j)) * mvPolynomialInProof_5 (PpImpl m (T \ (univFilter_8 z).filter (· ≤ k))) * matrixInProof_61 k, ?_, ?_⟩
      · rw [totalDegree_neg, hMvPolynomialIdentity_18, Finset.card_insert_of_notMem hjT]
        refine totalDegree_finsetSum_le fun k hk => ?_
        have hkj : k < j := by simpa using hk
        have h1 := totalDegreeLeCard_5 z δ m hT (T \ (univFilter_8 z).filter (· ≤ k))
          (fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
        have h2 : δ * (T \ (univFilter_8 z).filter (· ≤ k)).card + δ * ((univFilter_8 z).filter (· ≤ k)).card =
            δ * T.card := by
          rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card (hsub k hkj)]
        have h3 := (pderivLeTotalDegree_6 k (m j)).trans (hT j iooCarrier_5).2.1
        refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [mvPolynomialEqTotalDegree_4, mvPolynomialEqTotalDegree_4]
        have h4 := hAddIdentity_141 k hkj
        nlinarith
      · rw [hMvPolynomialIdentity_18, PpImpl, Finset.prod_insert hjT, ← PpImpl, map_mul, mul_comm (aeval η (pderiv j (m j))),
          mul_assoc, hrel, map_neg, map_sum, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k < j := by simpa using hk
        rw [mulIdentity_1459 m (hsub k hkj), map_mul, map_mul, map_mul, aevalIdentity_633, aevalIdentity_633, ← matrixInProof_1006 k hkj]
        ring
  exact fun j => key j.val j rfl

end

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E

open MvPolynomial

theorem univFilterFilter : CharZeroMvPolynomialCondition_34 := by
  classical
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ ξ m η d i _ hT hG _ _ hd j
  obtain ⟨G, hG1Impl, hG2Impl⟩ := CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqAeval_43 z δ m η d i hT hG.2.2.2.1 hd j
  have hsub : (univFilter_8 z).filter (· ≤ j) ⊆ univFilter_8 z := Finset.filter_subset _ _
  refine ⟨CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.PpImpl m (univFilter_8 z \ (univFilter_8 z).filter (· ≤ j))) * G, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqTotalDegree_4]
    have h1 := CountPosIffAevalEquivApplyCoeTheory.totalDegreeLeCard_5 z δ m hT (univFilter_8 z \ (univFilter_8 z).filter (· ≤ j)) Finset.sdiff_subset
    have h2 : δ * (univFilter_8 z \ (univFilter_8 z).filter (· ≤ j)).card + δ * ((univFilter_8 z).filter (· ≤ j)).card =
        δ * (univFilter_8 (n := 10) z).card := by
      rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hsub]
    have h3 : (univFilter_8 (n := 10) z).card ≤ 10 := by
      simpa using Finset.card_le_univ (univFilter_8 (n := 10) z)
    have h4 : δ * (univFilter_8 (n := 10) z).card ≤ 10 * δ := by nlinarith
    omega
  · show aeval η (CountPosIffAevalEquivApplyCoeTheory.PpImpl m (univFilter_8 z)) * d (η j) = _
    rw [CountPosIffAevalEquivApplyCoeTheory.mulIdentity_1459 m hsub, map_mul, map_mul, CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633, mul_assoc, hG2Impl]

end IsogenyEstimates.E

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

open MvPolynomial

noncomputable section

variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem totalDegreeBound_50 : (IsogenyEstimates.HasDerivAtCondition_2 ℤ).totalDegree ≤ 3 := by
  unfold IsogenyEstimates.HasDerivAtCondition_2 IsogenyEstimates.charpolyCarrier_4 IsogenyEstimates.charpolyCarrier_3
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; norm_num

def mvPolynomialInProof_274 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  bind₁ (fun i => lam (Fin.castAdd 5 i)) (IsogenyEstimates.HasDerivAtCondition_2 ℤ) * bind₁ (fun i => lam (Fin.natAdd 5 i)) (IsogenyEstimates.HasDerivAtCondition_2 ℤ)

def mvPolynomialInProof_6 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  mvPolynomialInProof_54 z m * mvPolynomialInProof_274 lam

theorem mvPolynomialBound_46 (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : LamIsHomogeneousCondition δ lam mu) :
    (mvPolynomialInProof_274 lam).totalDegree ≤ 6 := by
  have h1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hL.1 i).1.totalDegree_le
  refine (totalDegree_mul _ _).trans ?_
  have a := (IsogenyEstimates.G.lamBind (Fin 5) (Fin 10) (IsogenyEstimates.HasDerivAtCondition_2 ℤ) (fun i => lam (Fin.castAdd 5 i))).2
    (fun i => h1 _)
  have b := (IsogenyEstimates.G.lamBind (Fin 5) (Fin 10) (IsogenyEstimates.HasDerivAtCondition_2 ℤ) (fun i => lam (Fin.natAdd 5 i))).2
    (fun i => h1 _)
  have c := totalDegreeBound_50
  omega

theorem mvPolynomialLeMul_7 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hT : ConstVarSaturationData z δ m) :
    (mvPolynomialInProof_54 z m).totalDegree ≤ 10 * δ := by
  have h := totalDegreeLeCard_5 z δ m hT (univFilter_8 z) (subset_refl _)
  have h3 : (univFilter_8 (n := 10) z).card ≤ 10 := by simpa using Finset.card_le_univ (univFilter_8 (n := 10) z)
  have h4 : δ * (univFilter_8 (n := 10) z).card ≤ 10 * δ := by nlinarith
  exact h.trans h4

theorem mvPolynomialLeAdd_27 (z δ : ℕ) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : LamIsHomogeneousCondition δ lam mu)
    (hT : ConstVarSaturationData z δ m) : (mvPolynomialInProof_6 z lam m).totalDegree ≤ 10 * δ + 6 :=
  (totalDegree_mul _ _).trans (add_le_add (mvPolynomialLeMul_7 z δ m hT) (mvPolynomialBound_46 δ lam mu hL))

theorem lamEqAeval_2 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) :
    mvPolynomialEqDet z lam m η = aeval η (mvPolynomialInProof_6 z lam m) := by
  unfold mvPolynomialEqDet mvPolynomialInProof_6 mvPolynomialInProof_274
  rw [map_mul, map_mul, aeval_bind₁, aeval_bind₁, mul_assoc]
  rfl

theorem totalDegreeEqAeval_4 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (i : Fin 10)
    (hδ : 1 ≤ δ) (hT : ConstVarSaturationData z δ m) (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η) (hΔ : aeval η (mvPolynomialInProof_54 z m) ≠ 0)
    (hi : i.val < z) (hd : DetIdentityCondition z η d i) (X : MvPolynomial (Fin 10) ℚ) :
    ∃ A : MvPolynomial (Fin 10) ℚ, A.totalDegree ≤ X.totalDegree + 10 * δ ∧
      aeval η (mvPolynomialInProof_54 z m) * d (aeval η X) = aeval η A := by
  choose addValuationInProof_9 addValuationInProof_7 addValuationInProof_8 using IsogenyEstimates.E.univFilterFilter F FractionRingMvPolynomialCarrier z δ ξ m η d i hδ hT hG hΔ hi hd
  refine ⟨∑ j, pderiv j X * addValuationInProof_9 j, ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun j _ =>
      (totalDegree_mul _ _).trans (add_le_add (pderivLeTotalDegree_6 j X) (addValuationInProof_7 j))
  · rw [differentialEqAevalAeval d (fun r => d.map_algebraMap r) η X, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← addValuationInProof_8 j]; ring

end

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E

open MvPolynomial

theorem lamHu_4 : CharZeroLamCondition_5 := by
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ ξ lam mu m η hδ hL hT hG hu
  have hu' : aeval η (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m) ≠ 0 := by rwa [← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2]
  have hΔ : aeval η (mvPolynomialInProof_54 z m) ≠ 0 := by
    intro h; apply hu'; rw [CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6, map_mul, h, zero_mul]
  have hUdImpl := CountPosIffAevalEquivApplyCoeTheory.mvPolynomialLeAdd_27 z δ lam mu m hL hT
  refine ⟨fun k => ⟨⟨0, by simp, by simp⟩, fun φ ψ hφ hψ => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨submonoidInProof, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    exact ⟨⟨submonoidInProof + G2, (totalDegree_add _ _).trans (max_le h1 h2), by rw [map_add, add_div]⟩,
      ⟨-submonoidInProof, by rw [totalDegree_neg]; exact h1, by rw [map_neg, neg_div]⟩⟩
  · intro k k' φ ψ hφ hψ
    obtain ⟨submonoidInProof, h1, rfl⟩ := hφ
    obtain ⟨G2, h2, rfl⟩ := hψ
    refine ⟨submonoidInProof * G2, (totalDegree_mul _ _).trans ?_, by rw [map_mul, pow_add, div_mul_div_comm]⟩
    rw [Nat.mul_add]; exact add_le_add h1 h2
  · intro k k' hkk' φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkk'
    refine ⟨G * CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m) ^ c, (totalDegree_mul _ _).trans ?_, ?_⟩
    · have := totalDegree_pow (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m)) c
      rw [CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqTotalDegree_4] at this
      have h2 : c * (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m).totalDegree ≤ c * (30 * δ) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [map_mul, map_pow, CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633, ← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2, pow_add]
      field_simp
  · intro d i hi hd k φ hφ
    obtain ⟨G, h1, rfl⟩ := hφ
    obtain ⟨hHdGtHff, hAddValuation_29, hAddValuation_27⟩ := CountPosIffAevalEquivApplyCoeTheory.totalDegreeEqAeval_4 z δ ξ m η d i hδ hT hG hΔ hi hd G
    obtain ⟨CharZeroDetCondition, hAddValuation_28, hAddValuation_26⟩ := CountPosIffAevalEquivApplyCoeTheory.totalDegreeEqAeval_4 z δ ξ m η d i hδ hT hG hΔ hi hd
      (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m))
    rw [CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqTotalDegree_4] at hAddValuation_28
    rw [CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633, ← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2] at hAddValuation_26
    have hDerivBound := CountPosIffAevalEquivApplyCoeTheory.mvPolynomialBound_46 δ lam mu hL
    refine ⟨CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m) * CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_274 lam) * hHdGtHff -
      C (k : ℚ) * G * CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_274 lam) * CharZeroDetCondition, ?_, ?_⟩
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        rw [CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqTotalDegree_4, CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqTotalDegree_4]
        nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
        refine (Nat.add_le_add_right (Nat.add_le_add_right (totalDegree_mul _ _) _) _).trans ?_
        rw [CountPosIffAevalEquivApplyCoeTheory.mvPolynomialEqTotalDegree_4, totalDegree_C]
        nlinarith
    · have hUV : mvPolynomialEqDet z lam m η = aeval η (mvPolynomialInProof_54 z m) * aeval η (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_274 lam) := by
        rw [CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2, CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6, map_mul]
      set u := mvPolynomialEqDet z lam m η with starProjectionInProof
      set a := aeval η G
      set Δ' := aeval η (mvPolynomialInProof_54 z m)
      set v := aeval η (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_274 lam)
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633,
        CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633, ← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2, aeval_C, ← hAddValuation_27, ← hAddValuation_26, Derivation.leibniz_div,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have hvImpl : v ≠ 0 := by intro h; apply hu; rw [hUV, h, mul_zero]
      have hWIdentity_2 : Δ' ≠ 0 := hΔ
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, inv_one, one_pow, one_mul,
          zero_add, mul_zero]
        rw [← starProjectionInProof, hUV]
        simp only [map_zero, zero_mul, sub_zero]
        field_simp
        ring
      · rw [Nat.add_sub_cancel]
        rw [← starProjectionInProof, hUV]
        simp only [algebraMap_eq, map_natCast]
        field_simp
        ring

end IsogenyEstimates.E

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

open MvPolynomial

noncomputable section

variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

theorem intermediateFieldAlgebraMap_4 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier)
    (hP : IsogenyEstimates.G.AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π) (c : ℚ) (hc : c ≠ 0) :
    nu (algebraMap ℚ FractionRingMvPolynomialCarrier c) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℚ (intermediateFieldInProof_26 z η) FractionRingMvPolynomialCarrier]
  exact hP.1 _ ((map_ne_zero_iff _ (algebraMap ℚ (intermediateFieldInProof_26 z η)).injective).mpr hc)

theorem intermediateFieldAlgebraMap (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ))
    (π : FractionRingMvPolynomialCarrier) (hP : IsogenyEstimates.G.AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π) (c : ℚ) :
    0 ≤ nu (algebraMap ℚ FractionRingMvPolynomialCarrier c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [intermediateFieldAlgebraMap_4 z η w nu π hP c hc]

theorem intermediateFieldSubalgebra_2 (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (w : Fin 10) (hw : w.val + 1 = z)
    (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier) (hP : IsogenyEstimates.G.AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π) :
    ∀ x ∈ subalgebraInProof_75 z η, 0 ≤ nu x := by
  intro x hx
  have hx' : x ∈ Algebra.adjoin ℚ (η '' relInProof_2 z) := hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j.val < z := hj
    by_cases hValuationLeOne_2 : j.val + 1 = z
    · have : j = w := Fin.ext (by omega)
      subst this; exact hP.2.1
    · have hk : η j ∈ intermediateFieldInProof_26 z η :=
        IntermediateField.subset_adjoin ℚ _ ⟨j, show j.val + 1 < z by omega, rfl⟩
      exact IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.algebraMapNonneg_2 (κ := intermediateFieldInProof_26 z η) nu hP.1 ⟨η j, hk⟩
  | algebraMap r => exact intermediateFieldAlgebraMap z η w nu π hP r
  | add x y _ _ hx hy => exact AddValuation.map_le_add nu hx hy
  | mul x y _ _ hx hy => rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem intermediateFieldMvPolynomial_2 (z δ : ℕ) {F : Type} [Field F] [CharZero F] (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier)
    (hP : IsogenyEstimates.G.AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π) (G : MvPolynomial (Fin 10) ℚ) :
    0 ≤ nu (aeval η G) := by
  have hη : ∀ i, 0 ≤ nu (η i) := fun i =>
    IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.valueNonneg_111 nu (subalgebraInProof_75 z η) (intermediateFieldSubalgebra_2 z η w hw nu π hP) (hG.2.2.1 i)
  induction G using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact intermediateFieldAlgebraMap z η w nu π hP a
  | add p q hp hq => rw [map_add]; exact AddValuation.map_le_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X, AddValuation.map_mul]; exact add_nonneg hp (hη n)

theorem bNeMvPolynomial_3 (G : MvPolynomial (Fin 10) ℚ) :
    ∃ b : ℤ, b ≠ 0 ∧ ∃ memPts : MvPolynomial (Fin 10) ℤ, mvPolynomialInProof_5 memPts = C (b : ℚ) * G ∧
      memPts.totalDegree ≤ G.totalDegree := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) G.coeffs
  have hb0Impl : (b : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hmem : C ((b : ℤ) : ℚ) * G ∈ Set.range (map (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    have hn' : G.coeff n ∈ G.coeffs := by
      refine mem_coeffs_iff.mpr ⟨n, ?_, rfl⟩
      rw [mem_support_iff] at hn ⊢
      rw [coeff_C_mul] at hn
      exact right_ne_zero_of_mul hn
    obtain ⟨r, hr⟩ := hb _ hn'
    refine ⟨r, ?_⟩
    rw [hr, Algebra.smul_def]
    rfl
  obtain ⟨memPts, encodeInProof_11⟩ := hmem
  refine ⟨b, hb0Impl, memPts, encodeInProof_11, ?_⟩
  rw [← mvPolynomialEqTotalDegree_4]
  show (map (algebraMap ℤ ℚ) memPts).totalDegree ≤ _
  rw [encodeInProof_11]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

end

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E

open MvPolynomial

theorem lamHu_5 (h5 : CharZeroMvPolynomialCondition_29) : CharZeroLamCondition_2 := by
  intro F _ _ FractionRingMvPolynomialCarrier _ _ z δ ξ lam mu m η w hw hδ hL hT hG hu nu π hP φ hφ hConstantCoeffEqZero
  obtain ⟨G, differentiableAtInProof_33, rfl⟩ := hφ
  have hδ1 : 1 ≤ δ := by omega
  have hu' : aeval η (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m) ≠ 0 := by rwa [← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2]
  have ha0 : aeval η G ≠ 0 := by intro h; apply hConstantCoeffEqZero; rw [h, zero_div]
  obtain ⟨b, hb0Impl, memPts, encodeInProof_11, hMemPts⟩ := CountPosIffAevalEquivApplyCoeTheory.bNeMvPolynomial_3 G
  have hAevalIdentity_232 : aeval η memPts = (b : FractionRingMvPolynomialCarrier) * aeval η G := by
    rw [← CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633, encodeInProof_11, map_mul, aeval_C]; simp
  have hAevalDistinct_32 : aeval η memPts ≠ 0 := by
    rw [hAevalIdentity_232]; exact mul_ne_zero (Int.cast_ne_zero.mpr hb0Impl) ha0
  have hnb : nu (b : FractionRingMvPolynomialCarrier) = 0 := by
    have := CountPosIffAevalEquivApplyCoeTheory.intermediateFieldAlgebraMap_4 z η w nu π hP (b : ℚ) (Int.cast_ne_zero.mpr hb0Impl)
    simpa using this
  have hA := h5 F FractionRingMvPolynomialCarrier z δ (30 * δ * 20) ξ m η memPts w hw hδ (by omega) hT hG (hMemPts.trans differentiableAtInProof_33) hAevalDistinct_32 nu π hP
  rw [hAevalIdentity_232, AddValuation.map_mul, hnb, zero_add] at hA
  obtain ⟨a, ha⟩ := IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.evalIdentity_13 nu ha0
  have ha1Impl : 0 ≤ a := by
    have := CountPosIffAevalEquivApplyCoeTheory.intermediateFieldMvPolynomial_2 z δ ξ m η hG w hw nu π hP G
    rw [ha] at this; exact_mod_cast this
  have ha2Impl : a ≤ ((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ) := by rw [ha] at hA; exact_mod_cast hA
  have hB := h5 F FractionRingMvPolynomialCarrier z δ (10 * δ + 6) ξ m η (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m) w hw hδ (by omega) hT hG
    (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialLeAdd_27 z δ lam mu m hL hT) hu' nu π hP
  rw [← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2] at hB
  obtain ⟨c, hc⟩ := IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.evalIdentity_13 nu hu
  have hc1 : 0 ≤ c := by
    have := CountPosIffAevalEquivApplyCoeTheory.intermediateFieldMvPolynomial_2 z δ ξ m η hG w hw nu π hP (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_5 (CountPosIffAevalEquivApplyCoeTheory.mvPolynomialInProof_6 z lam m))
    rw [CountPosIffAevalEquivApplyCoeTheory.aevalIdentity_633, ← CountPosIffAevalEquivApplyCoeTheory.lamEqAeval_2, hc] at this; exact_mod_cast this
  have hc2Impl : c ≤ ((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ) := by rw [hc] at hB; exact_mod_cast hB
  have hC2Nonneg : nu (mvPolynomialEqDet z lam m η ^ 20) = ((20 * c : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hc, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_num
  rw [IsogenyEstimates.G.ExistsLeastOfBddMapLtSumTheory.mvPolynomialIdentity_17 nu ha hC2Nonneg (pow_ne_zero _ hu)]
  have hd2Impl : 600 ≤ δ ^ 2 := by nlinarith
  have n1 : δ ^ 24 * (30 * δ * 20) ≤ δ ^ 27 := by
    have : 30 * δ * 20 ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc δ ^ 24 * (30 * δ * 20) ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have n2Impl : 20 * (δ ^ 24 * (10 * δ + 6)) ≤ δ ^ 27 := by
    have : 20 * (10 * δ + 6) ≤ δ ^ 3 := by
      rw [show δ ^ 3 = δ * δ ^ 2 by ring]; nlinarith
    calc 20 * (δ ^ 24 * (10 * δ + 6)) = δ ^ 24 * (20 * (10 * δ + 6)) := by ring
      _ ≤ δ ^ 24 * δ ^ 3 := Nat.mul_le_mul_left _ this
      _ = δ ^ 27 := by ring
  have hNeZeroIffDistinct : (((δ ^ 24 * (30 * δ * 20) : ℕ) : ℤ)) ≤ ((relInProof_6 δ : ℕ) : ℤ) := by
    unfold relInProof_6; exact_mod_cast n1
  have hNeZeroIffDistinct_2 : 20 * (((δ ^ 24 * (10 * δ + 6) : ℕ) : ℤ)) ≤ ((relInProof_6 δ : ℕ) : ℤ) := by
    unfold relInProof_6; exact_mod_cast n2Impl
  constructor
  · exact_mod_cast (show -((relInProof_6 δ : ℕ) : ℤ) ≤ a - 20 * c by omega)
  · exact_mod_cast (show a - 20 * c ≤ ((relInProof_6 δ : ℕ) : ℤ) by omega)

end IsogenyEstimates.E

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

open MvPolynomial

noncomputable section

variable {FractionRingMvPolynomialCarrier : Type} [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]

def mvPolynomialInProof_757 (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  L.foldr (fun k q => pderiv k q) p

theorem mvPolynomialEqPderiv_6 (k : Fin 10) (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) :
    mvPolynomialInProof_757 (k :: L) p = pderiv k (mvPolynomialInProof_757 L p) := rfl

theorem mvPolynomialIdentity_661 (L : List (Fin 10)) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 10) ℤ) :
    mvPolynomialInProof_757 L (∑ x ∈ s, f x) = ∑ x ∈ s, mvPolynomialInProof_757 L (f x) := by
  induction L with
  | nil => rfl
  | cons k L ih => rw [mvPolynomialEqPderiv_6, ih, map_sum]; rfl

theorem mvPolynomialSubsetVars_2 (L : List (Fin 10)) (p : MvPolynomial (Fin 10) ℤ) : (mvPolynomialInProof_757 L p).vars ⊆ p.vars := by
  induction L with
  | nil => exact subset_refl _
  | cons k L ih => exact (pderivSubsetVars_3 k _).trans ih

def foldrFinsupp (L : List (Fin 10)) : Fin 10 →₀ ℕ := L.foldr (fun k s => Finsupp.single k 1 + s) 0

theorem foldrFinsuppEqCount (L : List (Fin 10)) (k : Fin 10) : foldrFinsupp L k = L.count k := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    show (Finsupp.single j 1 + foldrFinsupp L : Fin 10 →₀ ℕ) k = _
    rw [Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : j = k <;> simp [h, add_comm]

def submoduleInProof_3 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) : ℤ :=
  ∏ k : Fin 10, (((β k).descFactorial (L.count k) : ℕ) : ℤ)

theorem submoduleIdentity_244 (k : Fin 10) (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) :
    submoduleInProof_3 (k :: L) β = submoduleInProof_3 L β * (((β k - L.count k : ℕ) : ℤ)) := by
  classical
  have h : ∀ j, (((β j).descFactorial ((k :: L).count j) : ℕ) : ℤ) =
      (((β j).descFactorial (L.count j) : ℕ) : ℤ) *
        (if j = k then (((β k - L.count k : ℕ) : ℤ)) else 1) := by
    intro j
    rw [List.count_cons]
    by_cases hj : j = k
    · subst hj; simp [Nat.descFactorial_succ, mul_comm]
    · have : (k == j) = false := by simpa using Ne.symm hj
      simp [this, hj]
  unfold submoduleInProof_3
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    if_pos (Finset.mem_univ _)]

theorem mvPolynomialEqMonomial_25 (L : List (Fin 10)) (β : Fin 10 →₀ ℕ) (c : ℤ) :
    mvPolynomialInProof_757 L (monomial β c) = monomial (β - foldrFinsupp L) (c * submoduleInProof_3 L β) := by
  induction L with
  | nil =>
    show monomial β c = monomial (β - 0) (c * ∏ k : Fin 10, (((β k).descFactorial 0 : ℕ) : ℤ))
    simp
  | cons k L ih =>
    rw [mvPolynomialEqPderiv_6, ih, pderiv_monomial, submoduleIdentity_244]
    have he : β - foldrFinsupp L - Finsupp.single k 1 = β - foldrFinsupp (k :: L) := by
      ext j
      show β j - foldrFinsupp L j - (Finsupp.single k 1 : Fin 10 →₀ ℕ) j = β j - foldrFinsupp (k :: L) j
      rw [foldrFinsuppEqCount, foldrFinsuppEqCount, List.count_cons, Finsupp.single_apply]
      by_cases h : k = j
      · subst h; simp; omega
      · have : (k == j) = false := by simpa using h
        simp [h, this]
    rw [he, Finsupp.tsub_apply, foldrFinsuppEqCount]
    congr 1
    ring

def foldrInProof_7 (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (L : List (Fin 10)) (x : FractionRingMvPolynomialCarrier) : FractionRingMvPolynomialCarrier :=
  L.foldr (fun k y => d k y) x

theorem foldrEqZero_7 (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (L : List (Fin 10)) : foldrInProof_7 d L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons k L ih => show d k (foldrInProof_7 d L 0) = 0; rw [ih, map_zero]

theorem foldrEqAeval (z : ℕ) (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hSpanGtWithLp : ∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i) (lv : FractionRingMvPolynomialCarrier)
    (hkerImpl : ∀ i : Fin 10, i.val < z → d i lv = 0) (L : List (Fin 10)) (hL : ∀ k ∈ L, k.val < z)
    {n : ℕ} (p : Fin n → MvPolynomial (Fin 10) ℤ) (hp : ∀ i, (p i).vars ⊆ univFilter_4 z) :
    foldrInProof_7 d L (∑ i, aeval η (p i) * lv ^ i.val) = ∑ i, aeval η (mvPolynomialInProof_757 L (p i)) * lv ^ i.val := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have hk : k.val < z := hL k (by simp)
    show d k (foldrInProof_7 d L _) = _
    rw [ih (fun j hj => hL j (by simp [hj])), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, hkerImpl k hk]
    simp only [smul_zero, mul_zero, zero_mul, zero_add, smul_eq_mul]
    rw [aevalIdentity_64 z η (d k) k hk (hSpanGtWithLp k hk) _ ((mvPolynomialSubsetVars_2 L _).trans (hp i)), mvPolynomialEqPderiv_6, mul_comm]

end

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

theorem factorialLePow_2 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    matrixZMod_7 δ + 1 + matrixZMod_18 z δ 1 * (2 * (δ ^ 2 * matrixZMod_7 δ) + matrixZMod_18 z δ 1) + matrixZMod_7 δ ≤ δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have xRepInProof_3 : ∀ a b : ℕ, b = a + 1 → δ ^ a + δ ^ a ≤ δ ^ b := fun a b hb => by
    rw [hb, pow_succ]
    have := Nat.mul_le_mul_left (δ ^ a) (show 2 ≤ δ by omega)
    omega
  have hK : matrixZMod_7 δ ≤ δ ^ 14 := by
    unfold matrixZMod_7 matrixZMod
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have depCondition_6 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have := xRepInProof_3 14 15 rfl
    have : 1 ≤ δ ^ 14 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : matrixZMod_7 δ + 1 ≤ δ ^ 15 := by omega
  have h10Impl : 10 ≤ δ ^ 15 := le_trans (by omega : 10 ≤ δ) (by simpa using hp 1 15 (by norm_num))
  have hN : matrixZMod_18 z δ 1 ≤ δ ^ 166 := by
    unfold matrixZMod_18
    have a1 : (matrixZMod_7 δ * 1 + 1) ^ z ≤ δ ^ 150 :=
      calc (matrixZMod_7 δ * 1 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left (by omega) z
        _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = δ ^ 150 := by ring
    have a2 : (matrixZMod_7 δ * 1 + 1) ^ z * (matrixZMod_7 δ + 1) ≤ δ ^ 165 :=
      calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul a1 hK1
        _ = δ ^ 165 := by ring
    have a3 : 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 165 :=
      calc 10 * (δ ^ 14 * 1 + 1) ^ 10 ≤ δ ^ 15 * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul h10Impl (Nat.pow_le_pow_left (by omega) 10)
        _ = δ ^ 165 := by ring
    have := xRepInProof_3 165 166 rfl
    omega
  have hM : 2 * (δ ^ 2 * matrixZMod_7 δ) + matrixZMod_18 z δ 1 ≤ δ ^ 167 := by
    have b1Impl : δ ^ 2 * matrixZMod_7 δ ≤ δ ^ 16 :=
      calc δ ^ 2 * matrixZMod_7 δ ≤ δ ^ 2 * δ ^ 14 := Nat.mul_le_mul_left _ hK
        _ = δ ^ 16 := by ring
    have b2Impl := xRepInProof_3 16 17 rfl
    have b3Impl := hp 17 166 (by norm_num)
    have b4Impl := xRepInProof_3 166 167 rfl
    omega
  have hE : matrixZMod_18 z δ 1 * (2 * (δ ^ 2 * matrixZMod_7 δ) + matrixZMod_18 z δ 1) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hN hM
      _ = δ ^ 333 := by ring
  have c1 := hp 15 333 (by norm_num)
  have c2 := hp 14 333 (by norm_num)
  have c3Impl := xRepInProof_3 333 334 rfl
  have ofNatCond := xRepInProof_3 334 335 rfl
  have ofNatCond_2 := hp 335 20000 (by norm_num)
  omega

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

open MvPolynomial

theorem polynomialDistinct_14 (h5 : MvPolynomialTotalDegreeCondition_29) (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F) (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier]
    [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier)
    (hδ : 1024 ≤ δ) (hS : LamAevalCondition (appendInProof y q) z δ ξ lam mu m) (hG : IntermediateFieldAdjoinCondition_8 z δ ξ m η)
    (hSpanGtWithLp : ∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i)
    (hkerImpl : ∀ i : Fin 10, i.val < z → d i (aevalLam lam η 0) = 0) :
    ∃ MatrixRootCondition : Polynomial ℤ, MatrixRootCondition ≠ 0 ∧ Polynomial.aeval (y 0) MatrixRootCondition = 0 ∧ MatrixRootCondition.natDegree ≤ matrixZMod_7 δ ∧
      ∀ n, (MatrixRootCondition.coeff n).natAbs ≤ OutEqCondition z δ 1 (δ ^ 2) := by
  classical
  obtain ⟨hz, hL, hx, hT, -⟩ := hS
  have hδ2 : 1 ≤ δ ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨b, ⟨i0, hi0Impl⟩, hb, A, -, hrel⟩ := h5 z δ 1 (δ ^ 2) m 1 (lam 0) hz hδ le_rfl hδ2 hT
    (by rw [totalDegree_one]; exact Nat.zero_le _) (hL.1 0).1.totalDegree_le
    (IsogenyEstimates.G.MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialLeOne_6.trans Nat.one_le_two_pow) (hL.1 0).2
  set lv := aeval η (lam 0) with hlv
  have hkerImpl_2 : ∀ i : Fin 10, i.val < z → d i lv = 0 := fun i hi => hkerImpl i hi
  have hsum : ∑ i : Fin (matrixZMod_7 δ + 1), aeval η (b i) * lv ^ i.val = 0 := by
    have h := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, map_one, one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_eq_zero fun j hj => ?_
    have iooCarrier_5 : z ≤ j.val := (Finset.mem_filter.mp hj).2
    rw [hG.2.2.2.1 j iooCarrier_5, mul_zero]
  set U := Finset.univ.biUnion (fun i => (b i).support) with hU
  have hNeInProof : (b i0).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨hValuePos_27, filterInProof_54⟩ := hNeInProof
  obtain ⟨α, hSubmoduleIdentity_79, hExistsMaxImageFinsupp⟩ := Finset.exists_max_image U (fun β => Finsupp.degree β)
    ⟨hValuePos_27, Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, filterInProof_54⟩⟩
  obtain ⟨i1Impl, -, hMemBiUnion⟩ := Finset.mem_biUnion.mp hSubmoduleIdentity_79
  have hmax : ∀ i, ∀ β ∈ (b i).support, α ≤ β → β = α := by
    intro i β hβ hle
    have h1 := hExistsMaxImageFinsupp β (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hβ⟩)
    have h2 : Finsupp.degree β = Finsupp.degree α + Finsupp.degree (β - α) := by
      rw [← map_add, add_tsub_cancel_of_le hle]
    have h3 : β - α = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    exact le_antisymm (tsub_eq_zero_iff_le.mp h3) hle
  have hMaxIdentity_4 : ∀ k, α k ≠ 0 → k.val < z := by
    intro k hk
    have hkv : k ∈ (b i1Impl).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨α, hMemBiUnion, Finsupp.mem_support_iff.mpr hk⟩
    have := (hb i1Impl).1 hkv
    simpa [univFilter_4] using this
  set L := (Finsupp.toMultiset α).toList with hLdef
  have hcountImpl : ∀ k, L.count k = α k := by
    intro k; rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hLz : ∀ k ∈ L, k.val < z := by
    intro k hk; apply hMaxIdentity_4; rw [← hcountImpl]; exact (List.count_pos_iff.mpr hk).ne'
  have hopImpl := foldrEqAeval z η d hSpanGtWithLp lv hkerImpl_2 L hLz b (fun i => (hb i).1)
  rw [hsum, foldrEqZero_7] at hopImpl
  have hpd : ∀ i, mvPolynomialInProof_757 L (b i) = C ((b i).coeff α * submoduleInProof_3 L α) := by
    intro i
    conv_lhs => rw [as_sum (b i)]
    rw [mvPolynomialIdentity_661, Finset.sum_eq_single α]
    · rw [mvPolynomialEqMonomial_25, show α - foldrFinsupp L = 0 by ext k; simp [foldrFinsuppEqCount, hcountImpl]]
      rfl
    · intro β hβ hNeInProof
      have hW : submoduleInProof_3 L β = 0 := by
        by_contra hcon
        apply hNeInProof (hmax i β hβ ?_)
        intro k
        by_contra hk
        push_neg at hk
        apply hcon
        unfold submoduleInProof_3
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by rw [hcountImpl]; exact hk)]; rfl
      rw [mvPolynomialEqMonomial_25, hW, mul_zero, monomial_zero]
    · intro hα
      rw [mvPolynomialEqMonomial_25, notMem_support_iff.mp hα, zero_mul, monomial_zero]
  have hPolynomialGtAlgebraMap : submoduleInProof_3 L α ≠ 0 := by
    unfold submoduleInProof_3
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [hcountImpl k, Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have hIteratedPreimageMembership : ∑ i : Fin (matrixZMod_7 δ + 1), (((b i).coeff α : ℤ) : FractionRingMvPolynomialCarrier) * lv ^ i.val = 0 := by
    simp only [hpd, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_mul, map_mul, map_intCast] at hopImpl
    have h' : ∑ i : Fin (matrixZMod_7 δ + 1), (((b i).coeff α : ℤ) : FractionRingMvPolynomialCarrier) * ((submoduleInProof_3 L α : ℤ) : FractionRingMvPolynomialCarrier) * lv ^ i.val =
        ((submoduleInProof_3 L α : ℤ) : FractionRingMvPolynomialCarrier) * ∑ i : Fin (matrixZMod_7 δ + 1), (((b i).coeff α : ℤ) : FractionRingMvPolynomialCarrier) * lv ^ i.val := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hopImpl] at h'
    exact ((mul_eq_zero.mp h'.symm).resolve_left (Int.cast_ne_zero.mpr hPolynomialGtAlgebraMap))
  have hGLeMul_2 : aeval η (∑ i : Fin (matrixZMod_7 δ + 1), C (((b i).coeff α : ℤ) : ℚ) * mvPolynomialInProof_5 (lam 0) ^ i.val) = 0 := by
    simp only [map_sum, map_mul, map_pow, aeval_C, aevalIdentity_633, eq_ratCast, Rat.cast_intCast]
    exact hIteratedPreimageMembership
  have hAddValuation_11 := hG.2.2.2.2.2.2 _ hGLeMul_2
  have hy0 : aeval ξ (lam 0) = y 0 := by
    rw [hx 0]; exact Fin.append_left y q (0 : Fin 5)
  simp only [map_sum, map_mul, map_pow, aeval_C, aevalIdentity_633, hy0, eq_ratCast, Rat.cast_intCast] at hAddValuation_11
  refine ⟨∑ i : Fin (matrixZMod_7 δ + 1), Polynomial.C ((b i).coeff α) * Polynomial.X ^ i.val, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun P : Polynomial ℤ => P.coeff i1Impl.val) h0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i1Impl (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at h
    exact (mem_support_iff.mp hMemBiUnion) h
  · simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast,
      map_intCast]
    exact hAddValuation_11
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  · intro n
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < matrixZMod_7 δ + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm)))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      have := (hb ⟨n, hn⟩).2.2 α
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · rw [Finset.sum_eq_zero (fun j _ => if_neg (fun h' => hn (by rw [h']; exact j.2)))]
      simp

end IsogenyEstimates.E.CountPosIffAevalEquivApplyCoeTheory

namespace IsogenyEstimates.E

theorem lamPolynomialDistinct (h5 : MvPolynomialTotalDegreeCondition_29) : NumberFieldLamCondition_5 := by
  intro F _ _ y q z δ ξ lam mu m FractionRingMvPolynomialCarrier _ _ η d hδ hS hG hSpanGtWithLp hkerImpl
  have hz : z ≤ 10 := hS.1
  obtain ⟨MatrixRootCondition, hSqNorm, hPz, hdegImpl, hcb⟩ :=
    CountPosIffAevalEquivApplyCoeTheory.polynomialDistinct_14 h5 F y q z δ ξ lam mu m FractionRingMvPolynomialCarrier η d hδ hS hG hSpanGtWithLp hkerImpl
  have hh := IsogenyEstimates.G.isAlgebraicAlgebraMap_2 F MatrixRootCondition (y 0) hSqNorm hPz
  set K := matrixZMod_7 δ with hK
  set E := matrixZMod_18 z δ 1 * (2 * (δ ^ 2 * K) + matrixZMod_18 z δ 1) with hE
  have hPowEqUnfold_2 : OutEqCondition z δ 1 (δ ^ 2) = 2 ^ E := by unfold OutEqCondition; rfl
  have hnorm : IsogenyEstimates.G.supportCoeff_7 MatrixRootCondition ≤ 2 ^ (K + 1 + E) := by
    unfold IsogenyEstimates.G.supportCoeff_7
    calc ∑ i ∈ MatrixRootCondition.support, (MatrixRootCondition.coeff i).natAbs ≤ ∑ i ∈ MatrixRootCondition.support, OutEqCondition z δ 1 (δ ^ 2) :=
          Finset.sum_le_sum fun n _ => hcb n
      _ = MatrixRootCondition.support.card * OutEqCondition z δ 1 (δ ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (K + 1) * OutEqCondition z δ 1 (δ ^ 2) := Nat.mul_le_mul_right _
          ((Finset.card_le_card (Polynomial.supp_subset_range_natDegree_succ.trans
            (Finset.range_mono (by omega)))).trans (Finset.card_range _).le)
      _ ≤ 2 ^ (K + 1) * 2 ^ E := by rw [hPowEqUnfold_2]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (K + 1 + E) := by rw [← pow_add]
  have hLogBound_38 : Real.log (IsogenyEstimates.G.supportCoeff_7 MatrixRootCondition) ≤ ((K + 1 + E : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ IsogenyEstimates.G.supportCoeff_7 MatrixRootCondition := IsogenyEstimates.G.FinprodInvDistribCiSupMonoTheory.natDegreeSupportLe MatrixRootCondition hSqNorm
    have h2 : (IsogenyEstimates.G.supportCoeff_7 MatrixRootCondition : ℝ) ≤ (2 : ℝ) ^ (K + 1 + E) := by exact_mod_cast hnorm
    have h3 := Real.log_two_lt_d9
    have h4 : (0 : ℝ) ≤ ((K + 1 + E : ℕ) : ℝ) := Nat.cast_nonneg _
    calc Real.log _ ≤ Real.log ((2 : ℝ) ^ (K + 1 + E)) := Real.log_le_log (by linarith) h2
      _ = ((K + 1 + E : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((K + 1 + E : ℕ) : ℝ) := by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hLogEqLogNonneg_3 : Real.log (MatrixRootCondition.natDegree : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hdegImpl)
  have hfin : K + 1 + E + K ≤ AddSubmonoidIsFormCondition δ := by
    unfold AddSubmonoidIsFormCondition; exact CountPosIffAevalEquivApplyCoeTheory.factorialLePow_2 z δ hz hδ
  calc affineHeightImpl (y 0) ≤ _ := hh
    _ ≤ ((K + 1 + E : ℕ) : ℝ) + (K : ℝ) := add_le_add hLogBound_38 hLogEqLogNonneg_3
    _ ≤ (AddSubmonoidIsFormCondition δ : ℝ) := by exact_mod_cast hfin

end IsogenyEstimates.E
