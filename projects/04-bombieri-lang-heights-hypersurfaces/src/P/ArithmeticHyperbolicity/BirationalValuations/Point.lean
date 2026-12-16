import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting

namespace Arithmetic.BombieriLang.FractionsHomogeneousTheory

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem aevalEqAlgebraMap_3 {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← hdegImpl, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def mvPolynomialInProof_777 (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem mvPolynomialIsHomogeneous_35 (P : MvPolynomial (Fin (M + 1)) k) :
    (mvPolynomialInProof_777 P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem aevalIdentity_248 {v : Fin (M + 1) → F} (hvImpl : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (mvPolynomialInProof_777 P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [mvPolynomialInProof_777, hvImpl, map_sum]

theorem aevalEqTotalDegree_2 (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (mvPolynomialInProof_777 P) := by
  rw [← aevalIdentity_248 (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    aevalEqAlgebraMap_3 (mvPolynomialIsHomogeneous_35 P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def ArithmeticAbelianHeightsCondition_14 (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem mulNeZeroMapMul {a b : K} {PQ mvPolynomialInProof_1066 : MvPolynomial σ k × MvPolynomial σ k} (ha : ArithmeticAbelianHeightsCondition_14 x v a PQ)
    (hb : ArithmeticAbelianHeightsCondition_14 x v b mvPolynomialInProof_1066) :
    ArithmeticAbelianHeightsCondition_14 x v (a + b) (PQ.1 * mvPolynomialInProof_1066.2 + mvPolynomialInProof_1066.1 * PQ.2, PQ.2 * mvPolynomialInProof_1066.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x mvPolynomialInProof_1066.2 * ha.2 + aeval x PQ.2 * hb.2

theorem powGt_31 {a b : K} {PQ mvPolynomialInProof_1066 : MvPolynomial σ k × MvPolynomial σ k} (ha : ArithmeticAbelianHeightsCondition_14 x v a PQ)
    (hb : ArithmeticAbelianHeightsCondition_14 x v b mvPolynomialInProof_1066) : ArithmeticAbelianHeightsCondition_14 x v (a * b) (PQ.1 * mvPolynomialInProof_1066.1, PQ.2 * mvPolynomialInProof_1066.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x mvPolynomialInProof_1066.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem mapNegLinearCombination {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : ArithmeticAbelianHeightsCondition_14 x v a PQ) :
    ArithmeticAbelianHeightsCondition_14 x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem algebraMapInProof_132 (c : k) : ArithmeticAbelianHeightsCondition_14 x v (algebraMap k K c) (C c, 1) := by
  simp [ArithmeticAbelianHeightsCondition_14]

theorem mvPolynomialInProof_858 (i : σ) : ArithmeticAbelianHeightsCondition_14 x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [ArithmeticAbelianHeightsCondition_14]

variable (k x v) in
def IncCondition : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem aevalIdentity_507 (hvImpl : IncCondition k x v) {a : K} {PQ mvPolynomialInProof_1066 : MvPolynomial σ k × MvPolynomial σ k}
    (h : ArithmeticAbelianHeightsCondition_14 x v a PQ) (h' : ArithmeticAbelianHeightsCondition_14 x v a mvPolynomialInProof_1066) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v mvPolynomialInProof_1066.1 / aeval v mvPolynomialInProof_1066.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := hvImpl (PQ.1 * mvPolynomialInProof_1066.2 - mvPolynomialInProof_1066.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def subringInProof_465 : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, ArithmeticAbelianHeightsCondition_14 x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, powGt_31 ha hb⟩
  one_mem' := ⟨(1, 1), by simp [ArithmeticAbelianHeightsCondition_14]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, mulNeZeroMapMul ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [ArithmeticAbelianHeightsCondition_14]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, mapNegLinearCombination ha⟩

theorem subringIffMvPolynomial_2 {a : K} :
    a ∈ subringInProof_465 k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, ArithmeticAbelianHeightsCondition_14 x v a PQ :=
  Iff.rfl

variable (k x v) in
def basicOpenEqPresheaf (a : subringInProof_465 k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (subringIffMvPolynomial_2.mp a.2).choose

theorem arithmeticInProof_312 (a : subringInProof_465 k x v) : ArithmeticAbelianHeightsCondition_14 x v a (basicOpenEqPresheaf k x v a) :=
  (subringIffMvPolynomial_2.mp a.2).choose_spec

variable (k x v) in
def aevalInProof_50 (a : subringInProof_465 k x v) : F := aeval v (basicOpenEqPresheaf k x v a).1 / aeval v (basicOpenEqPresheaf k x v a).2

theorem aevalIdentity_543 (hvImpl : IncCondition k x v) {a : subringInProof_465 k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : ArithmeticAbelianHeightsCondition_14 x v a PQ) :
    aevalInProof_50 k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  aevalIdentity_507 hvImpl (arithmeticInProof_312 a) h

def pointInProof_15 (hvImpl : IncCondition k x v) : PointImpl K F where
  A := subringInProof_465 k x v
  φ :=
    { toFun := aevalInProof_50 k x v
      map_one' := by
        rw [aevalIdentity_543 hvImpl (a := 1) (PQ := (1, 1)) (by simp [ArithmeticAbelianHeightsCondition_14])]
        simp
      map_mul' := fun a b => by
        rw [aevalIdentity_543 hvImpl (powGt_31 (arithmeticInProof_312 a) (arithmeticInProof_312 b)), aevalInProof_50,
          aevalInProof_50, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [aevalIdentity_543 hvImpl (a := 0) (PQ := (0, 1)) (by simp [ArithmeticAbelianHeightsCondition_14])]
        simp
      map_add' := fun a b => by
        rw [aevalIdentity_543 hvImpl (mulNeZeroMapMul (arithmeticInProof_312 a) (arithmeticInProof_312 b)), aevalInProof_50,
          aevalInProof_50, div_add_div _ _ (arithmeticInProof_312 a).1 (arithmeticInProof_312 b).1]
        simp only [map_mul, map_add]
        ring }

theorem pointEqAeval_2 (hvImpl : IncCondition k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : ArithmeticAbelianHeightsCondition_14 x v a PQ) : (pointInProof_15 hvImpl).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (pointInProof_15 hvImpl).A := ⟨PQ, h⟩
  simp only [PointImpl.val, ha, ↓reduceDIte]
  exact aevalIdentity_543 hvImpl (a := ⟨a, ha⟩) h

end Fractions

end Arithmetic.BombieriLang.FractionsHomogeneousTheory

namespace Arithmetic.BombieriLang

open FractionsHomogeneousTheory

theorem mvPolynomialAeval_34 : ModelMvPolynomialCondition_2 := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.adjoin_x ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, mvPolynomialInProof_777 (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => mvPolynomialIsHomogeneous_35 _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, aevalIdentity_248 Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have hT0Impl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have hvImpl : IncCondition k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [aevalEqTotalDegree_2 y h0, hy.2 _ _ (mvPolynomialIsHomogeneous_35 P)
        (by rw [aevalIdentity_248 Y.x_zero]; exact hP), mul_zero]
    refine ⟨pointInProof_15 hvImpl, fun t ht => subringIffMvPolynomial_2.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨subringIffMvPolynomial_2.mpr ⟨_, mvPolynomialInProof_858 i⟩, ?_⟩⟩
    · rw [aevalEqTotalDegree_2 y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (hT0Impl t ht)
    · rw [pointEqAeval_2 hvImpl (algebraMapInProof_132 c)]
      simp
    · rw [pointEqAeval_2 hvImpl (mvPolynomialInProof_858 i)]
      simp [h0]

end Arithmetic.BombieriLang
