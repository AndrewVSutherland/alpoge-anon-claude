import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TotalDegreeCondition
import P.EllipticTranscendence.DifferentialElimination.LamBind

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G

namespace MonomialZeroAtLeastTwoTheory

open MvPolynomial

abbrev ModelSpecCondition_2 : Type := MvPolynomial (Fin 5) ℤ

theorem pderivIdentity_2 (f : ModelSpecCondition_2) : IsogenyEstimates.D ℤ f = pderiv 0 f - (2 * IsogenyEstimates.YaImpl ℤ ^ 2 * (2 * IsogenyEstimates.charpolyCarrier ℤ - 1)) * pderiv 1 f +
    IsogenyEstimates.YaImpl ℤ * ((IsogenyEstimates.charpolyCarrier_2 ℤ ^ 2 - IsogenyEstimates.charpolyCarrier_4 ℤ) * pderiv 2 f + (4 * (IsogenyEstimates.charpolyCarrier_2 ℤ * IsogenyEstimates.charpolyCarrier_4 ℤ - IsogenyEstimates.charpolyCarrier_3 ℤ)) * pderiv 3 f +
      (6 * (IsogenyEstimates.charpolyCarrier_2 ℤ * IsogenyEstimates.charpolyCarrier_3 ℤ - IsogenyEstimates.charpolyCarrier_4 ℤ ^ 2)) * pderiv 4 f) + IsogenyEstimates.ratFunc_6 ℤ * pderiv 2 f := by
  simp only [IsogenyEstimates.D, IsogenyEstimates.e, IsogenyEstimates.rangeIdentity_3, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem totalDegreeLeN_7 {a b : ModelSpecCondition_2} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem totalDegreeLeN_3 {a b : ModelSpecCondition_2} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem totalDegreeLeAdd_19 {a b : ModelSpecCondition_2} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem totalDegreeLeMul_5 {a : ModelSpecCondition_2} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem totalDegreeLeOne_8 (i : Fin 5) : (X i : ModelSpecCondition_2).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem ofNatNonpos (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ModelSpecCondition_2).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem totalDegreeNonpos : (1 : ModelSpecCondition_2).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem pderivLeTotalDegree_17 (i : Fin 5) (f : ModelSpecCondition_2) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem totalDegreeBound_19 (f : ModelSpecCondition_2) : (IsogenyEstimates.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => pderivLeTotalDegree_17 k f
    have key : (IsogenyEstimates.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [pderivIdentity_2]
      refine totalDegreeLeN_7 (totalDegreeLeN_7 (totalDegreeLeN_3 ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (totalDegreeLeAdd_19 (totalDegreeLeAdd_19 (totalDegreeLeAdd_19 (ofNatNonpos 2) (totalDegreeLeMul_5 2 (totalDegreeLeOne_8 1)))
          (totalDegreeLeN_3 (totalDegreeLeAdd_19 (ofNatNonpos 2) (totalDegreeLeOne_8 0)) (totalDegreeNonpos.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (totalDegreeLeAdd_19 (totalDegreeLeOne_8 1) (totalDegreeLeN_7 (n := 2 + (f.totalDegree - 1)) (totalDegreeLeN_7 ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (totalDegreeLeAdd_19 (totalDegreeLeN_3 (totalDegreeLeMul_5 2 (totalDegreeLeOne_8 2)) ((totalDegreeLeOne_8 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (totalDegreeLeAdd_19 (totalDegreeLeAdd_19 (ofNatNonpos 4)
            (totalDegreeLeN_3 (totalDegreeLeAdd_19 (totalDegreeLeOne_8 2) (totalDegreeLeOne_8 3)) ((totalDegreeLeOne_8 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (totalDegreeLeAdd_19 (totalDegreeLeAdd_19 (ofNatNonpos 6)
            (totalDegreeLeN_3 (totalDegreeLeAdd_19 (totalDegreeLeOne_8 2) (totalDegreeLeOne_8 4)) (totalDegreeLeMul_5 2 (totalDegreeLeOne_8 3)))) (hp 4)).trans (by omega)
      · exact (totalDegreeLeAdd_19 (totalDegreeLeAdd_19 (totalDegreeLeAdd_19 (totalDegreeLeOne_8 1) (totalDegreeLeOne_8 0)) (totalDegreeLeN_3 (totalDegreeLeOne_8 0)
          (totalDegreeNonpos.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem oneIdentity_240 (i : Fin 5) : l1InProof_2 (X i : ModelSpecCondition_2) = 1 := by
  rw [X, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]
  rfl

theorem unfoldSupportNegEq_4 (f : ModelSpecCondition_2) : l1InProof_2 (-f) = l1InProof_2 f := by
  unfold l1InProof_2
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem subLeAdd_30 (f g : ModelSpecCondition_2) : l1InProof_2 (f - g) ≤ l1InProof_2 f + l1InProof_2 g := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq_4 g]
  exact MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 _ _

theorem ofNatEqN (n : ℕ) [n.AtLeastTwo] : l1InProof_2 (OfNat.ofNat n : ModelSpecCondition_2) = n := by
  rw [← map_ofNat C n, MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs]
  rfl

theorem mulBoundInProof_411 {a b : ModelSpecCondition_2} {p q : ℕ} (ha : l1InProof_2 a ≤ p) (hb : l1InProof_2 b ≤ q) :
    l1InProof_2 (a * b) ≤ p * q :=
  (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 a b).trans (Nat.mul_le_mul ha hb)

theorem addBound_748 {a b : ModelSpecCondition_2} {p q : ℕ} (ha : l1InProof_2 a ≤ p) (hb : l1InProof_2 b ≤ q) :
    l1InProof_2 (a + b) ≤ p + q :=
  (MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 a b).trans (Nat.add_le_add ha hb)

theorem subLeAdd_34 {a b : ModelSpecCondition_2} {p q : ℕ} (ha : l1InProof_2 a ≤ p) (hb : l1InProof_2 b ≤ q) :
    l1InProof_2 (a - b) ≤ p + q :=
  (subLeAdd_30 a b).trans (Nat.add_le_add ha hb)

theorem powBoundInProof_1846 {a : ModelSpecCondition_2} {p : ℕ} (n : ℕ) (ha : l1InProof_2 a ≤ p) : l1InProof_2 (a ^ n) ≤ p ^ n :=
  (MaxSynthPendingDepthMemZmultiplesTheory.powBoundInProof_328 a n).trans (Nat.pow_le_pow_left ha n)

theorem oneBound_437 (i : Fin 5) : l1InProof_2 (X i : ModelSpecCondition_2) ≤ 1 := (oneIdentity_240 i).le

theorem ofNatLeN (n : ℕ) [n.AtLeastTwo] : l1InProof_2 (OfNat.ofNat n : ModelSpecCondition_2) ≤ n := (ofNatEqN n).le

theorem totalDegreeBound_53 (f : ModelSpecCondition_2) : l1InProof_2 (IsogenyEstimates.D ℤ f) ≤ 31 * (f.totalDegree * l1InProof_2 f) := by
  have hp : ∀ k : Fin 5, l1InProof_2 (pderiv k f) ≤ f.totalDegree * l1InProof_2 f :=
    fun k => (pderivSupport (Fin 5) k f).1
  rw [pderivIdentity_2]
  have c1 : l1InProof_2 (2 * IsogenyEstimates.YaImpl ℤ ^ 2 * (2 * IsogenyEstimates.charpolyCarrier ℤ - 1) : ModelSpecCondition_2) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    mulBoundInProof_411 (mulBoundInProof_411 (ofNatLeN 2) (powBoundInProof_1846 2 (oneBound_437 1)))
      (subLeAdd_34 (mulBoundInProof_411 (ofNatLeN 2) (oneBound_437 0)) MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialLeOne_6)
  have c2 : l1InProof_2 (IsogenyEstimates.charpolyCarrier_2 ℤ ^ 2 - IsogenyEstimates.charpolyCarrier_4 ℤ : ModelSpecCondition_2) ≤ 1 ^ 2 + 1 :=
    subLeAdd_34 (powBoundInProof_1846 2 (oneBound_437 2)) (oneBound_437 3)
  have c3Impl : l1InProof_2 (4 * (IsogenyEstimates.charpolyCarrier_2 ℤ * IsogenyEstimates.charpolyCarrier_4 ℤ - IsogenyEstimates.charpolyCarrier_3 ℤ) : ModelSpecCondition_2) ≤ 4 * (1 * 1 + 1) :=
    mulBoundInProof_411 (ofNatLeN 4) (subLeAdd_34 (mulBoundInProof_411 (oneBound_437 2) (oneBound_437 3)) (oneBound_437 4))
  have ofNatCond : l1InProof_2 (6 * (IsogenyEstimates.charpolyCarrier_2 ℤ * IsogenyEstimates.charpolyCarrier_3 ℤ - IsogenyEstimates.charpolyCarrier_4 ℤ ^ 2) : ModelSpecCondition_2) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    mulBoundInProof_411 (ofNatLeN 6) (subLeAdd_34 (mulBoundInProof_411 (oneBound_437 2) (oneBound_437 4)) (powBoundInProof_1846 2 (oneBound_437 3)))
  have ofNatCond_2 : l1InProof_2 (IsogenyEstimates.ratFunc_6 ℤ : ModelSpecCondition_2) ≤ 1 * 1 * (1 + 1) :=
    mulBoundInProof_411 (mulBoundInProof_411 (oneBound_437 1) (oneBound_437 0)) (subLeAdd_34 (oneBound_437 0) MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialLeOne_6)
  refine (addBound_748 (addBound_748 (subLeAdd_34 (hp 0) (mulBoundInProof_411 c1 (hp 1)))
    (mulBoundInProof_411 (oneBound_437 1) (addBound_748 (addBound_748 (mulBoundInProof_411 c2 (hp 2)) (mulBoundInProof_411 c3Impl (hp 3)))
      (mulBoundInProof_411 ofNatCond (hp 4))))) (mulBoundInProof_411 ofNatCond_2 (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end MonomialZeroAtLeastTwoTheory

open MvPolynomial MonomialZeroAtLeastTwoTheory

theorem succIterateSuccApply_2 : TotalDegreeCondition_3 := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact totalDegreeLeOne_8 i
    · simp [oneIdentity_240]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(totalDegreeBound_19 _).trans (by omega), (totalDegreeBound_53 _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(IsogenyEstimates.D ℤ))^[j] (X i)).totalDegree * l1InProof_2 ((⇑(IsogenyEstimates.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end IsogenyEstimates.G
