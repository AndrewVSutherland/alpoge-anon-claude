module
public import P.AbcRelativeForms.MinimalPolynomialModels.HermiteConditionFramesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide Polynomial IntermediateField Module

namespace HEfinHouseTheory

theorem addEqPow_50 (k b : ℕ) : arithmeticSubmoduleMatrix_54 (k + 1) b = 2 ^ arithmeticSubmoduleMatrix_54 k b := by
  rw [arithmeticSubmoduleMatrix_54, arithmeticSubmoduleMatrix_54, Function.iterate_succ_apply']

theorem addIdentity_700 (b : ℕ) : arithmeticSubmoduleMatrix_54 0 b = b + 1 := rfl

theorem monotoneInProof_89 (k : ℕ) : Monotone (arithmeticSubmoduleMatrix_54 k) := fun a c h =>
  (Monotone.iterate (fun x y hxy => Nat.pow_le_pow_right (by norm_num) hxy) k) (Nat.succ_le_succ h)

theorem powBoundInProof_1032 (b : ℕ) : 4 * (b + 1) ^ 2 ≤ arithmeticSubmoduleMatrix_54 2 b := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 * (b + 1) ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (2 * (b + 1)) ≤ arithmeticSubmoduleMatrix_54 2 b := by
    rw [addEqPow_50, addEqPow_50, addIdentity_700]; exact Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2 ^ (2 * (b + 1)) = 4 * (2 ^ b) ^ 2 := by ring
  rw [h4] at h3
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans h3

theorem powBoundInProof_1630 (b : ℕ) : b ^ ((2 * b + 1) * (b + 1)) ≤ arithmeticSubmoduleMatrix_54 4 b := by
  set e := (2 * b + 1) * (b + 1)
  have h0 : b + e ≤ arithmeticSubmoduleMatrix_54 2 b := le_trans (by simp only [e]; nlinarith) (powBoundInProof_1032 b)
  have h1 : b * e ≤ arithmeticSubmoduleMatrix_54 3 b := by
    rw [addEqPow_50]
    calc b * e ≤ 2 ^ b * 2 ^ e := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2 ^ (b + e) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h0
  rw [addEqPow_50]
  calc b ^ e ≤ (2 ^ b) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (b * e) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

theorem xLeSub {x b : ℕ} (h : x ≤ arithmeticSubmoduleMatrix_54 4 b) : x ≤ arithmeticSubmoduleMatrix_54 5 b - 1 := by
  have : arithmeticSubmoduleMatrix_54 4 b < arithmeticSubmoduleMatrix_54 5 b := by rw [addEqPow_50]; exact Nat.lt_two_pow_self
  omega

theorem subIdentity_200 (b : ℕ) : framesInProof_6 (arithmeticSubmoduleMatrix_54 5 b - 1) = framesInProof_2 b := by
  have : 0 < arithmeticSubmoduleMatrix_54 5 b := by rw [addEqPow_50]; positivity
  rw [framesInProof_6, framesInProof_2, show arithmeticSubmoduleMatrix_54 3 (arithmeticSubmoduleMatrix_54 5 b - 1) = (fun x => 2 ^ x)^[3] (arithmeticSubmoduleMatrix_54 5 b) by
    rw [arithmeticSubmoduleMatrix_54, Nat.sub_add_cancel this], arithmeticSubmoduleMatrix_54, arithmeticSubmoduleMatrix_54, ← Function.iterate_add_apply]

theorem finrankLeMinpoly_4 {K L : Type*} [Field K] [Field L] [Algebra K L] (s : Finset L)
    (hs : ∀ x ∈ s, IsIntegral K x) :
    finrank K (adjoin K (s : Set L)) ≤ ∏ x ∈ s, (minpoly K x).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, adjoin_union, Finset.prod_insert ha]
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (adjoin.finrank (hs a (by simp))).le ?_)
    exact ih fun x hx => hs x (by simp [hx])

theorem minpolyBound_2 {K L : Type*} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L)
    [FiniteDimensional K E] {x : L} {p : E[X]} (hp : p ≠ 0) (hx : aeval x p = 0) :
    (minpoly K x).natDegree ≤ finrank K E * p.natDegree := by
  by_cases hxK : IsIntegral K x
  swap
  · simp [minpoly.eq_zero hxK]
  have hxE : IsIntegral E x := IsAlgebraic.isIntegral ⟨p, hp, hx⟩
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional hxE
  have : FiniteDimensional K E⟮x⟯ := FiniteDimensional.trans K E E⟮x⟯
  have : FiniteDimensional K (E⟮x⟯.restrictScalars K) := ‹FiniteDimensional K E⟮x⟯›
  have : Module.Free E E⟮x⟯ := Module.Free.of_divisionRing _ _
  have hle : K⟮x⟯ ≤ E⟮x⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E x)
  rw [← adjoin.finrank hxK]
  calc finrank K K⟮x⟯ ≤ finrank K (E⟮x⟯.restrictScalars K) := finrank_le_of_le_right hle
    _ = finrank K E * finrank E E⟮x⟯ := (Module.finrank_mul_finrank K E E⟮x⟯).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [adjoin.finrank hxE]; exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E x hp hx))

theorem lmulEqProd {F : Type} [Field F] [NumberField F] (x₀ : F) {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) :
    (Algebra.lmul ℚ F x₀).charpoly.map (algebraMap ℚ ℂ) = ∏ i, (X - C (σ i x₀)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun q : ℚ => (q : ℂ)) Rat.cast_injective
  intro q
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  have hl : algebraMap ℚ (Module.End ℚ F) q - Algebra.lmul ℚ F x₀ = Algebra.lmul ℚ F (algebraMap ℚ F q - x₀) := by
    rw [map_sub, AlgHom.commutes]
  show eval _ _ = eval _ _
  rw [eval_map, hq, eval₂_at_apply, LinearMap.eval_charpoly, hl, ← Algebra.norm_apply,
    Algebra.norm_eq_prod_embeddings ℚ ℂ, ← Equiv.prod_comp σ, eval_prod]
  simp

theorem xBound_33 (k x : ℕ) : x ≤ arithmeticSubmoduleMatrix_54 k x := by
  induction k with
  | zero => rw [addIdentity_700]; omega
  | succ k ih => rw [addEqPow_50]; exact ih.trans Nat.lt_two_pow_self.le

theorem rangeEqAdd_28 {R : Type*} [Semiring R] (d : ℕ) (c : ℕ → R) (k : ℕ) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).coeff k = (if k = d then 1 else 0) + (if k < d then c k else 0) := by
  simp [coeff_X_pow]

theorem sumMemRange_19 {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ) (c : ℕ → R) :
    (X ^ d + ∑ l ∈ Finset.range d, C (c l) * X ^ l).Monic := by
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun l => C (c l) * X ^ l)]
  exact degree_sum_fin_lt _

theorem prodEqRange_3 {K : Type*} [Field K] [Infinite K] {d : ℕ} {g : K} (hg : g ≠ 0) (z : Fin d → K) (a : ℕ → K)
    (h : ∏ i, (X - C (z i)) = X ^ d + ∑ l ∈ Finset.range d, C (a l) * X ^ l) :
    ∏ i, (X - C (g * z i)) = X ^ d + ∑ l ∈ Finset.range d, C (g ^ (d - l) * a l) * X ^ l := by
  apply Polynomial.funext
  intro u
  have hu := congrArg (eval (u / g)) h
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_add, eval_pow, eval_finsetSum, eval_mul] at hu ⊢
  have e1 : ∏ i, (u - g * z i) = g ^ d * ∏ i, (u / g - z i) := by
    rw [show g ^ d = ∏ _i : Fin d, g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp
  rw [e1, hu, mul_add, Finset.mul_sum, ← mul_pow, mul_div_cancel₀ _ hg]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [show g ^ d = g ^ (d - l) * g ^ l by rw [← pow_add, Nat.sub_add_cancel hl.le], div_pow]
  field_simp

section House
variable {X : ℕ} (scaleInProof_6 : MaxDerivationCondition) (hX : 2 ≤ X)
include scaleInProof_6 hX

theorem lmulInProof {s a b : ℕ} {y : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (hab : a ≤ b) : DerivationMvPolynomialCondition X b y :=
  (scaleInProof_6 s X a b y 0 hX).1 h hab

theorem maxInProof_41 {s a b : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X b y') :
    DerivationMvPolynomialCondition X (max a b + 1) (y + y') :=
  (scaleInProof_6 s X a b y y' hX).2.2.1 h h'

theorem lmulInProof_2 {s a b : ℕ} {y y' : integralClosureIntermediateField s} (h : DerivationMvPolynomialCondition X a y) (h' : DerivationMvPolynomialCondition X b y') : DerivationMvPolynomialCondition X (a + b) (y * y') :=
  (scaleInProof_6 s X a b y y' hX).2.2.2.1 h h'

theorem mvPolynomialTotalDegreeC {s b : ℕ} (n : ℤ) (hn : n.natAbs ≤ X ^ b) : DerivationMvPolynomialCondition X b (n : integralClosureIntermediateField s) := by
  have hS : MatrixDerivationCondition X b (MvPolynomial.C n : mvPolynomialFractionRing_2 s) := by
    classical
    refine ⟨(MvPolynomial.totalDegree_C n).le.trans (Nat.zero_le _), ?_⟩
    by_cases h0 : n = 0
    · simp [supportCoeff, h0]
    · rw [supportCoeff, MvPolynomial.support_C]
      simp only [h0, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C]
      exact hn
  simpa using (scaleInProof_6 s X 0 b 0 0 hX).2.2.2.2.1 _ hS

theorem derivationMvPolynomial_9 {s : ℕ} (j : Fin s) : DerivationMvPolynomialCondition X 1 (derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) := by
  have hS : MatrixDerivationCondition X 1 (MvPolynomial.X j : mvPolynomialFractionRing_2 s) := by
    refine ⟨by simp, ?_⟩
    simp [supportCoeff, MvPolynomial.support_X]
    omega
  exact (scaleInProof_6 s X 0 1 0 0 hX).2.2.2.2.1 _ hS

theorem cardMembership_8 {s a : ℕ} {ι : Type*} (u : Finset ι) (f : ι → integralClosureIntermediateField s) (h : ∀ k ∈ u, DerivationMvPolynomialCondition X a (f k)) :
    DerivationMvPolynomialCondition X (a + u.card) (∑ k ∈ u, f k) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := a) 0 (by simp)
  | insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine lmulInProof scaleInProof_6 hX (maxInProof_41 scaleInProof_6 hX (h i (by simp)) (ih fun k hk => h k (by simp [hk]))) ?_
    omega

end House

theorem evalIdentity_291 (injectiveAlgebraMap_25 : PolynomialMonicCondition_4) {s : ℕ} (q : Polynomial (integralClosureIntermediateField s)) (χ : integralClosureIntermediateField s →+* ℂ) {c : ℂ}
    (hq : q.Monic) (hc : (q.map χ).IsRoot c) : ∃ y, q.IsRoot y ∧ χ y = c := by
  set l := ((q.map χ).roots).toList
  have hsplit : q.map χ = ∏ k : Fin l.length, (X - C l[k.1]) := by
    rw [Fin.prod_univ_fun_getElem l (fun z => X - C z), ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map χ) IsAlgClosed.card_roots_eq_natDegree).symm
  obtain ⟨y, hy, hyc⟩ := injectiveAlgebraMap_25 s l.length q χ (fun k => l[k.1]) hq hsplit
  have hmem : c ∈ l := by
    rw [Multiset.mem_toList, mem_roots (hq.map χ).ne_zero]; exact hc
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
  refine ⟨y k, ?_, by rw [hyc]; exact hk⟩
  rw [hy, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

theorem addBound_539 (k j b : ℕ) : arithmeticSubmoduleMatrix_54 k b ≤ arithmeticSubmoduleMatrix_54 (k + j) b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (by rw [← add_assoc, addEqPow_50]; exact Nat.lt_two_pow_self.le)

theorem valueNeZero_501 {s : ℕ} {n : ℤ} (hn : n ≠ 0) : (n : algebraicClosureIntegralClosure s) ≠ 0 := by
  have h : (n : algebraicClosureIntegralClosure s) = algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.C n)) := by
    simp
  rw [h]
  refine (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))).2 ?_)
  exact (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin s) ℤ)).2 hn

theorem addLePow_114 (b : ℕ) : b + 2 ≤ 4 * (b + 1) ^ 2 ∧ b * b + 3 * b + 3 ≤ 4 * (b + 1) ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

end HEfinHouseTheory

open HEfinHouseTheory

theorem scaleLmulCharpoly : HermiteConditionFramesCondition := by
  intro scaleInProof_5 scaleInProof_6 computableInProof_142 injectiveAlgebraMap_25 primeInProof_32 G _ hDetEqBy N b s r d F _ _ x₀ S σ hfin hsr hd hX hdb
  classical
  have hb : 1 ≤ b := by omega
  set g₀ : ℤ := S.scale with hg₀
  have hg0 : g₀ ≠ 0 := S.hScaleDistinct.1
  set w : Fin s ⊕ Fin r → ℚ := fun k => ∑ l, (S.left k l : ℚ) * lmulCharpoly d x₀ l with hw
  obtain ⟨χ, hχ⟩ := scaleInProof_5 s (fun j => (S.imLmEqReLm j : ℂ))
  have hDerivationEqAlgebraMap : χ.comp derivationInProof_4 = (algebraMap ℚ ℂ).comp (MvPolynomial.aeval S.imLmEqReLm).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro j; simp [hχ]
  have hlift : ∀ i : Fin r, ∃ y : integralClosureIntermediateField s, ((S.eqn i).map derivationInProof_4).IsRoot y ∧
      χ y = algebraMap ℚ ℂ (g₀ * w (.inr i)) := by
    intro i
    refine evalIdentity_291 injectiveAlgebraMap_25 _ χ ((S.eqnMonic i).1.map _) ?_
    have h0 := congrArg (algebraMap ℚ ℂ) (S.eqnMonic i).2.2
    rw [map_zero, hom_eval₂] at h0
    rw [Polynomial.map_map, hDerivationEqAlgebraMap, IsRoot, eval_map]
    exact h0
  choose t' hliftInProof_12 hliftInProof_9 using hlift
  have hAddIdentity_451 : ∀ i, DerivationMvPolynomialCondition N (b + 1) (t' i) := fun i =>
    computableInProof_142 N b s _ _ hX ((S.eqnMonic i).1.map _)
      (fun k => by rw [coeff_map]; exact (scaleInProof_6 s N 0 b 0 0 hX).2.2.2.2.1 _ ((S.eqnMonic i).2.1.2 k)) (hliftInProof_12 i)
  set v : Fin s ⊕ Fin r → integralClosureIntermediateField s := Sum.elim (fun j => (g₀ : integralClosureIntermediateField s) * derivationInProof_4 (MvPolynomial.X j)) t' with hvImpl
  have hAlgebraMapIdentity_77 : ∀ k, χ (v k) = algebraMap ℚ ℂ (g₀ * w k) := by
    rintro (j | i)
    · simp [hvImpl, hχ, hw, MvPolynomialSmallAevalIsLeftData.imLmEqReLm]
    · exact hliftInProof_9 i
  have hAddEqBy_138 : ∀ k, DerivationMvPolynomialCondition N (b + 1) (v k) := by
    rintro (j | i)
    · simpa [hvImpl] using lmulInProof_2 scaleInProof_6 hX (mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := b) g₀ S.hScaleDistinct.2) (derivationMvPolynomial_9 scaleInProof_6 hX j)
    · exact hAddIdentity_451 i
  set A : Fin d → integralClosureIntermediateField s := fun l => ∑ k, (S.right l k : integralClosureIntermediateField s) * v k with hA
  have hAlgebraMapIdentity_222 : ∀ l, χ (A l) = algebraMap ℚ ℂ (g₀ * lmulCharpoly d x₀ l) := by
    intro l
    have hMulEqMulAssoc : ∀ m, ∑ k, (S.right l k : ℚ) * S.left k m = if l = m then 1 else 0 := by
      intro m
      have h := congrFun (congrFun S.inv.2.1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have key : ∑ k, (S.right l k : ℚ) * (g₀ * w k) = g₀ * lmulCharpoly d x₀ l := by
      calc ∑ k, (S.right l k : ℚ) * (g₀ * w k) = ∑ k, ∑ m, (g₀ : ℚ) * ((S.right l k : ℚ) * S.left k m) * lmulCharpoly d x₀ m := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
        _ = ∑ m, (g₀ : ℚ) * (∑ k, (S.right l k : ℚ) * S.left k m) * lmulCharpoly d x₀ m := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
        _ = g₀ * lmulCharpoly d x₀ l := by simp [hMulEqMulAssoc]
    rw [← key]
    simp [hA, hAlgebraMapIdentity_77]
  have hAddEqBy_194 : ∀ l, DerivationMvPolynomialCondition N (3 * b + 1) (A l) := by
    intro l
    have h := cardMembership_8 scaleInProof_6 hX (a := b + (b + 1)) Finset.univ (fun k => (S.right l k : integralClosureIntermediateField s) * v k) fun k _ =>
      lmulInProof_2 scaleInProof_6 hX (mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := b) _ (S.inv.2.2.2 l k)) (hAddEqBy_138 k)
    refine lmulInProof scaleInProof_6 hX h ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  set cN : ℕ → integralClosureIntermediateField s := fun l => if h : l < d then (g₀ : integralClosureIntermediateField s) ^ (d - 1 - l) * A ⟨l, h⟩ else 0 with cardInProof_126
  set q : Polynomial (integralClosureIntermediateField s) := X ^ d + ∑ l ∈ Finset.range d, C (cN l) * X ^ l with circleMapInProof_6
  have hq : q.Monic := sumMemRange_19 d cN
  have hAddEqBy_140 : ∀ l, DerivationMvPolynomialCondition N (b * b + 3 * b + 1) (cN l) := by
    intro l
    by_cases hl : l < d
    · have hpowImpl : DerivationMvPolynomialCondition N (b * b) (((g₀ ^ (d - 1 - l) : ℤ)) : integralClosureIntermediateField s) := by
        refine mvPolynomialTotalDegreeC scaleInProof_6 hX _ ?_
        rw [Int.natAbs_pow, pow_mul]
        exact (Nat.pow_le_pow_left S.hScaleDistinct.2 _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      have h := lmulInProof_2 scaleInProof_6 hX hpowImpl (hAddEqBy_194 ⟨l, hl⟩)
      simp only [cardInProof_126, hl, ↓reduceDIte]
      push_cast at h
      exact lmulInProof scaleInProof_6 hX h (by omega)
    · simp only [cardInProof_126, hl, ↓reduceDIte]
      simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
  have hCoeffEqBy_17 : ∀ k, DerivationMvPolynomialCondition N (b * b + 3 * b + 2) (q.coeff k) := by
    intro k
    rw [circleMapInProof_6, rangeEqAdd_28]
    have h1 : DerivationMvPolynomialCondition N (b * b + 3 * b + 1) (if k = d then (1 : integralClosureIntermediateField s) else 0) := by
      split_ifs
      · simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := b * b + 3 * b + 1) 1 (by simp; exact Nat.one_le_pow _ _ (by omega))
      · simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    have h2 : DerivationMvPolynomialCondition N (b * b + 3 * b + 1) (if k < d then cN k else 0) := by
      split_ifs
      · exact hAddEqBy_140 k
      · simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := b * b + 3 * b + 1) 0 (by simp)
    simpa using maxInProof_41 scaleInProof_6 hX h1 h2
  set P := (Algebra.lmul ℚ F x₀).charpoly with lmulCharpoly_5
  have hPdeg : (P.map (algebraMap ℚ ℂ)).natDegree = d := by
    rw [(LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree, hfin]
  have hAevalIdentity_9 : ∏ i, (X - C (σ i x₀)) = X ^ d + ∑ l ∈ Finset.range d, C (algebraMap ℚ ℂ (P.coeff l)) * X ^ l := by
    rw [← lmulEqProd x₀ σ]
    conv_lhs => rw [((LinearMap.charpoly_monic _).map (algebraMap ℚ ℂ)).as_sum, hPdeg]
    simp only [coeff_map]
    rfl
  have hProdIdentity_10 : q.map χ = ∏ i, (X - C ((g₀ : ℂ) * σ i x₀)) := by
    rw [prodEqRange_3 (Int.cast_ne_zero.2 hg0) _ _ hAevalIdentity_9, circleMapInProof_6]
    simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 2
    simp only [cardInProof_126, hl, ↓reduceDIte, map_mul, map_pow, map_intCast, hAlgebraMapIdentity_222]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    simp only [lmulCharpoly, lmulCharpoly_5]
    ring
  obtain ⟨y, hqyImpl, hScale_3⟩ := injectiveAlgebraMap_25 s d q χ (fun i => (g₀ : ℂ) * σ i x₀) hq hProdIdentity_10
  have hMinpolyEqBy_2 : ∀ i, q.IsRoot (y i) := fun i => by
    rw [hqyImpl, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAddIdentity_311 : ∀ i, DerivationMvPolynomialCondition N (b * b + 3 * b + 3) (y i) := fun i => computableInProof_142 N _ s q (y i) hX hq hCoeffEqBy_17 (hMinpolyEqBy_2 i)
  have hfac : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have hprim := Complex.isPrimitiveRoot_exp d.factorial hfac
  obtain ⟨ζ, hIsAlgClosedExistsRoot, hDown⟩ := evalIdentity_291 injectiveAlgebraMap_25 (X ^ d.factorial - C (1 : integralClosureIntermediateField s)) χ (monic_X_pow_sub_C _ hfac)
    (c := Complex.exp (2 * Real.pi * Complex.I / d.factorial)) (by simp [hprim.pow_eq_one])
  have hFactorialIdentity_14 : ζ ^ d.factorial = 1 := by
    simpa [sub_eq_zero] using hIsAlgClosedExistsRoot
  have hByIdentity_366 : DerivationMvPolynomialCondition N 2 ζ := by
    refine computableInProof_142 N 1 s _ ζ hX (monic_X_pow_sub_C _ hfac) (fun k => ?_) hIsAlgClosedExistsRoot
    rw [coeff_sub, sub_eq_add_neg]
    have h0 : ∀ p : Prop, [Decidable p] → DerivationMvPolynomialCondition N 0 (if p then (1 : integralClosureIntermediateField s) else 0) := by
      intro p _
      split_ifs
      · simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := 0) 1 (by simp)
      · simpa using mvPolynomialTotalDegreeC scaleInProof_6 hX (s := s) (b := 0) 0 (by simp)
    have h1 := maxInProof_41 scaleInProof_6 hX (h0 (k = d.factorial)) ((scaleInProof_6 s N 0 0 _ 0 hX).2.1 (h0 (k = 0)))
    rw [coeff_X_pow, coeff_C]
    simpa [eq_comm] using h1
  set K := fractionRingAlgebraicClosure s
  have hint : ∀ z : integralClosureIntermediateField s, IsIntegral K (z : algebraicClosureIntegralClosure s) := fun z => z.2.tower_top
  set E := adjoin K ((Finset.univ.image fun i => (t' i : algebraicClosureIntegralClosure s) : Finset _) : Set (algebraicClosureIntegralClosure s)) with hE
  have hEfin : FiniteDimensional K E := finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hint _
  have hMinpolyEqBy_6 : ∀ i, (minpoly K (t' i : algebraicClosureIntegralClosure s)).natDegree ≤ b := by
    intro i
    have hm := (S.eqnMonic i).1.map (algebraMap (mvPolynomialFractionRing_2 s) K)
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans
      (natDegree_map_le.trans (S.eqnMonic i).2.1.1)
    have h := hliftInProof_12 i
    rw [IsRoot, eval_map_algebraMap] at h
    rw [aeval_map_algebraMap, show (t' i : algebraicClosureIntegralClosure s) = (integralClosureIntermediateField s).val (t' i) from rfl, aeval_algHom_apply, h, map_zero]
  have hFinrankEqBy_6 : finrank K E ≤ b ^ b := by
    refine (finrankLeMinpoly_4 _ fun x hx => ?_).trans ((Finset.prod_le_pow_card _ _ _ fun x hx => ?_).trans
      (Nat.pow_le_pow_right hb (Finset.card_image_le.trans (by simp; omega))))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hMinpolyEqBy_6 i
  set R : Subring (integralClosureIntermediateField s) := E.toSubalgebra.toSubring.comap (integralClosureIntermediateField s).val.toRingHom
  have aevalPderiv_4 : ∀ k, v k ∈ R := by
    rintro (j | i)
    · refine R.mul_mem (intCast_mem R _) ?_
      show ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ E
      rw [show ((derivationInProof_4 (MvPolynomial.X j) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
        algebraMap K (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) K (MvPolynomial.X j)) from
        (IsScalarTower.algebraMap_apply (mvPolynomialFractionRing_2 s) K (algebraicClosureIntegralClosure s) _)]
      exact E.algebraMap_mem _
    · show (t' i : algebraicClosureIntegralClosure s) ∈ E
      exact subset_adjoin K _ (by simp)
  have hByIdentity_602 : ∀ l, cN l ∈ R := by
    intro l
    by_cases hl : l < d
    · simp only [cardInProof_126, hl, ↓reduceDIte, hA]
      exact R.mul_mem (R.pow_mem (intCast_mem R _) _) (R.sum_mem fun k _ => R.mul_mem (intCast_mem R _) (aevalPderiv_4 k))
    · simp only [cardInProof_126, hl, ↓reduceDIte]
      exact R.zero_mem
  have hMinpolyEqBy_5 : ∀ i, (minpoly K (y i : algebraicClosureIntegralClosure s)).natDegree ≤ b ^ b * b := by
    intro i
    have hlifts : q.map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) ∈ lifts (algebraMap E (algebraicClosureIntegralClosure s)) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map, circleMapInProof_6, rangeEqAdd_28]
      have hmem : (if n = d then (1 : integralClosureIntermediateField s) else 0) + (if n < d then cN n else 0) ∈ R := by
        refine R.add_mem ?_ ?_ <;> split_ifs
        exacts [R.one_mem, R.zero_mem, hByIdentity_602 n, R.zero_mem]
      exact ⟨⟨_, hmem⟩, rfl⟩
    obtain ⟨p, hMaximalIdealIdentity_2, hpdeg, hHpdegLiftsAndNatDegreeEqAndMonic⟩ := lifts_and_natDegree_eq_and_monic hlifts (hq.map _)
    have hPolynomialIntegral : q.natDegree = d := by
      rw [hqyImpl, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    have hpe : aeval (y i : algebraicClosureIntegralClosure s) p = 0 := by
      rw [aeval_def, ← eval_map, hMaximalIdealIdentity_2, eval_map,
        show (y i : algebraicClosureIntegralClosure s) = algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) (y i) from rfl, eval₂_at_apply, (hMinpolyEqBy_2 i).eq_zero,
        map_zero]
    refine (minpolyBound_2 E hHpdegLiftsAndNatDegreeEqAndMonic.ne_zero hpe).trans ?_
    rw [hpdeg, (hq.natDegree_map _), hPolynomialIntegral]
    exact Nat.mul_le_mul hFinrankEqBy_6 hdb
  have hMinpolyEqBy_8 : (minpoly K (ζ : algebraicClosureIntegralClosure s)).natDegree ≤ b ^ b := by
    have hm : (X ^ d.factorial - C (1 : K)).Monic := monic_X_pow_sub_C _ hfac
    refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K _ hm.ne_zero ?_)).trans ?_
    · have h : ((ζ : algebraicClosureIntegralClosure s)) ^ d.factorial = 1 := by
        rw [← SubmonoidClass.coe_pow, hFactorialIdentity_14]; rfl
      simp [h]
    · rw [natDegree_X_pow_sub_C]
      exact d.factorial_le_pow.trans ((Nat.pow_le_pow_left hdb d).trans (Nat.pow_le_pow_right hb hdb))
  set inrLeValuation : Fin (d + 1) → integralClosureIntermediateField s := Fin.snoc (α := fun _ => integralClosureIntermediateField s) y ζ with hgvImpl
  have hMinpolyEqBy_11 : ∀ k, (minpoly K (inrLeValuation k : algebraicClosureIntegralClosure s)).natDegree ≤ b ^ b * b * b ^ b := by
    intro k
    induction k using Fin.lastCases with
    | last => simp only [hgvImpl, Fin.snoc_last]; exact hMinpolyEqBy_8.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | cast i => simp only [hgvImpl, Fin.snoc_castSucc]; exact (hMinpolyEqBy_5 i).trans (Nat.le_mul_of_pos_right _ (by positivity))
  set b' := arithmeticSubmoduleMatrix_54 5 b - 1 with hb'
  have hMap_7 : arithmeticSubmoduleMatrix_54 2 b ≤ arithmeticSubmoduleMatrix_54 4 b := addBound_539 2 2 b
  have hsq : 4 * (b + 1) ^ 2 ≤ b' := xLeSub ((powBoundInProof_1032 b).trans hMap_7)
  obtain ⟨hsq1, hsq2⟩ := addLePow_114 b
  have hrank : finrank K (adjoin K (Set.range fun k => (inrLeValuation k : algebraicClosureIntegralClosure s))) ≤ b' := by
    have hT : Set.range (fun k => (inrLeValuation k : algebraicClosureIntegralClosure s)) = ↑(Finset.univ.image fun k => (inrLeValuation k : algebraicClosureIntegralClosure s)) := by simp
    rw [hT]
    refine (finrankLeMinpoly_4 _ fun x hx => ?_).trans
      ((Finset.prod_le_pow_card _ _ (b ^ b * b * b ^ b) fun x hx => ?_).trans ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hint _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hMinpolyEqBy_11 i
    · calc (b ^ b * b * b ^ b) ^ (Finset.univ.image fun k => (inrLeValuation k : algebraicClosureIntegralClosure s)).card ≤ (b ^ b * b * b ^ b) ^ (d + 1) :=
            pow_le_pow_right₀ (Nat.one_le_iff_ne_zero.2 (by positivity)) (Finset.card_image_le.trans (by simp))
        _ ≤ b' := ?_
      refine xLeSub (le_trans ?_ (powBoundInProof_1630 b))
      rw [show b ^ b * b * b ^ b = b ^ (2 * b + 1) by ring, ← pow_mul]
      exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨Θ, hFramesMonotone_3, hFramesMonotone_2, hFramesMonotone⟩ := primeInProof_32 framesInProof_6 (monotoneInProof_89 3) (fun _ => le_rfl) N b' s (d + 1) inrLeValuation hX
    (by omega) (fun k => by
      induction k using Fin.lastCases with
      | last => simp only [hgvImpl, Fin.snoc_last]; exact lmulInProof scaleInProof_6 hX hByIdentity_366 (by omega)
      | cast i => simp only [hgvImpl, Fin.snoc_castSucc]; exact lmulInProof scaleInProof_6 hX (hAddIdentity_311 i) (by omega)) hrank
  rw [subIdentity_200] at hFramesMonotone_3
  have hSubLeIdentity_2 : b' ≤ G b := (Nat.sub_le _ _).trans ((addBound_539 5 3 b).trans (hDetEqBy b))
  have hbG : b ≤ G b := le_trans (by omega) hSubLeIdentity_2
  refine ⟨⟨Θ, ⟨lmulInProof scaleInProof_6 hX hFramesMonotone_3 (hDetEqBy b), hFramesMonotone_2.trans hSubLeIdentity_2⟩, χ, hχ, g₀,
    ⟨hg0, S.hScaleDistinct.2.trans (Nat.pow_le_pow_right (by omega) hbG)⟩, y,
    fun i => ⟨by have h := hFramesMonotone (Fin.castSucc i); simp only [hgvImpl, Fin.snoc_castSucc] at h; exact h, lmulInProof scaleInProof_6 hX (hAddIdentity_311 i) (by omega), hScale_3 i⟩,
    ζ, ⟨by have h := hFramesMonotone (Fin.last d); simp only [hgvImpl, Fin.snoc_last] at h; exact h, hFactorialIdentity_14, by rw [hDown]; exact hprim⟩, fun j => ?_⟩⟩
  set ι := algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s) with hι
  have maxInProof_7 : ((g₀ : ℤ) : algebraicClosureIntegralClosure s) ≠ 0 := valueNeZero_501 hg0
  have hqCImpl : ∏ i, (X - C (ι (y i))) = X ^ d + ∑ l ∈ Finset.range d, C (ι (cN l)) * X ^ l := by
    have h := congrArg (Polynomial.map ι) hqyImpl
    rw [circleMapInProof_6] at h
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_mul] at h
    exact h.symm
  set x : Fin d → algebraicClosureIntegralClosure s := fun i => ((g₀ : ℤ) : algebraicClosureIntegralClosure s)⁻¹ * ι (y i) with gramSchmidtNormedInProof
  have hx := prodEqRange_3 (inv_ne_zero maxInProof_7) (fun i => ι (y i)) (fun l => ι (cN l)) hqCImpl
  have hcoefImpl : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l = ι (A l) / (g₀ : algebraicClosureIntegralClosure s) := by
    intro l
    rw [hx, rangeEqAdd_28]
    simp only [l.2, l.2.ne, ↓reduceIte, ↓reduceDIte, cardInProof_126, zero_add, map_mul, map_pow, map_intCast, Fin.eta]
    rw [show d - l = d - 1 - l + 1 by omega, pow_succ]
    field_simp
    rw [← mul_pow, one_div, inv_mul_cancel₀ maxInProof_7, one_pow, one_mul]
  have hCoeffIdentity_53 : ∀ l : Fin d, (∏ i, (X - C (x i))).coeff l =
      (-1) ^ (d - l) * MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l)) := by
    intro l
    have hp : ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun t => X - C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hcard : Multiset.card (Finset.univ.val.map x) = d := by simp
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hmat : ∑ l, (S.left (.inl j) l : algebraicClosureIntegralClosure s) * ι (A l) = (g₀ : algebraicClosureIntegralClosure s) * ι (derivationInProof_4 (MvPolynomial.X j)) := by
    have indepInProof_39 : ∀ k, ∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * S.right l k = if Sum.inl j = k then 1 else 0 := by
      intro k
      have h := congrFun (congrFun S.inv.1 (.inl j)) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      exact_mod_cast h
    have h : ∑ l, (S.left (.inl j) l : integralClosureIntermediateField s) * A l = (g₀ : integralClosureIntermediateField s) * derivationInProof_4 (MvPolynomial.X j) := by
      simp only [hA, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, indepInProof_39]
      simp [hvImpl]
    simpa [map_sum, map_mul, map_intCast] using congrArg ι h
  refine ⟨∑ l : Fin d, MvPolynomial.C (S.left (.inl j) l * (-1) ^ (d - (l : ℕ))) *
    MvPolynomial.esymm (Fin d) ℤ (d - l), ?_⟩
  have hLmul_4 : (fun i => (y i : algebraicClosureIntegralClosure s) / (g₀ : algebraicClosureIntegralClosure s)) = x := funext fun i => by
    simp [gramSchmidtNormedInProof, hι, div_eq_inv_mul]
  rw [hLmul_4]
  simp only [map_sum, map_mul, map_intCast, map_pow, map_neg, map_one, eq_intCast]
  calc ∑ l : Fin d, (S.left (.inl j) l : algebraicClosureIntegralClosure s) * (-1) ^ (d - (l : ℕ)) *
        MvPolynomial.aeval x (MvPolynomial.esymm (Fin d) ℤ (d - l))
      = ∑ l : Fin d, (S.left (.inl j) l : algebraicClosureIntegralClosure s) * (ι (A l) / (g₀ : algebraicClosureIntegralClosure s)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_assoc, ← hCoeffIdentity_53, hcoefImpl]
    _ = (derivationInProof_4 (MvPolynomial.X j) : algebraicClosureIntegralClosure s) := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, hmat, mul_div_cancel_left₀ _ maxInProof_7]
        rfl

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
