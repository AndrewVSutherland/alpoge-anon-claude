import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

namespace SelfLeToNatApproxTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

def toFunProdGt (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (m : ℤ) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := prodGt X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [prodGt, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [prodGt, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem prodGtIdentity_8 (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (m : ℤ) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1)
    (i : ℤ) (q : F) : toFunProdGt hC X m hz i q = prodGt X m z P i q := rfl

theorem valueNeZero_426 (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, hsh, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.aevalEqZero_4 z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.aevalEqZero_4 z 1 z = 1 := by
    have h3 := hsh 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem prodGtIdentity_3 (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (m : ℤ) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1)
    (i j : ℤ) : prodGt X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, hsh, hcst, -⟩ := hC k F X P z hz
  rw [prodGt, mul_div_assoc, div_self (zpow_ne_zero m (valueNeZero_426 hC X hz)), ← map_one (algebraMap k F), hsh, hcst]
  simp only [sub_eq_zero]

theorem valueEqZero_1284 (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1) (g : F)
    {l : ℤ} (hl : l < P.valuationIdentity g) : P.aevalEqZero_4 z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem prodGtIffMul (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (m : ℤ) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ)
    (q : F) : (∀ l < i, prodGt X m z P l q = 0) ↔ P.oneLeFinrank (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, hgeImpl, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (hgeImpl i _).symm

theorem heightOneSpectrumDistinct_4 (hL : CardInjectiveSupportMonomialPrimes) (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (z : PlaceImpl k F → F)
    (hz : ∀ P : PlaceImpl k F, P.valuationIdentity (z P) = 1) (m : ℤ) (q : F) :
    {P : PlaceImpl k F | ¬ P.oneLeFinrank 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, PlaceImpl.oneLeFinrank]
  refine ((hL.ratFunc_4 k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem supportGtProdGt (hL : CardInjectiveSupportMonomialPrimes) (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (z : PlaceImpl k F → F)
    (hz : ∀ P : PlaceImpl k F, P.valuationIdentity (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : PlaceImpl k F × ℕ => prodGt X m (z x.1) x.1 (valuationSubringInProof_2 x.2) q).Finite := by
  have hB := heightOneSpectrumDistinct_4 hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.valuationIdentity (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, prodGt] at hx
  have hUnivGtGood : ¬ P.oneLeFinrank 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [valuationSubringInProof_2]; omega))
  refine Set.mem_prod.2 ⟨hUnivGtGood, ?_⟩
  have h1 : (-(P.valuationIdentity (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.valuationIdentity (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.valuationIdentity (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 hUnivGtGood)
  have h2 := Int.self_le_toNat (-(P.valuationIdentity (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (valueEqZero_1284 hC X (hz P) _ (by simp only [valuationSubringInProof_2]; omega))

theorem hasSumGtProdGt (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (m : ℤ) {P : PlaceImpl k F} {z : F} (hz : P.valuationIdentity z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    prodGt X m z P (valuationSubringInProof_2 j) (∑ j' ∈ J, w j' • (z ^ valuationSubringInProof_2 j' * X.D z ^ m)) = w j := by
  rw [← prodGtIdentity_8 hC X m hz, map_sum]
  simp only [map_smul, prodGtIdentity_8, prodGtIdentity_3 hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, valuationSubringInProof_2 j = valuationSubringInProof_2 j' ↔ j' = j := by
    intro j'
    simp only [valuationSubringInProof_2]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : CardInjectiveSupportMonomialPrimes) (hC : PlaceValuationIdentityCondition_4) (X : Frame k F) (n : ℤ) (z : PlaceImpl k F → F)
    (hz : ∀ P : PlaceImpl k F, P.valuationIdentity (z P) = 1) (Q : PlaceImpl k F) (v : PlaceImpl k F × ℕ →₀ k) :
    ∃ q, ∀ y : PlaceImpl k F × ℕ, y.1 ≠ Q → prodGt X n (z y.1) y.1 (valuationSubringInProof_2 y.2) q = v y := by
  obtain ⟨q, hq1Impl, hq2Impl⟩ := hL.placeCondition_3 k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ valuationSubringInProof_2 j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra hvImpl
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 hvImpl, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (prodGtIffMul hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ valuationSubringInProof_2 j * X.D (z P) ^ n))).2
      (by simpa using hq1Impl P hS) (valuationSubringInProof_2 j) (by simp only [valuationSubringInProof_2]; omega)
    rw [← prodGtIdentity_8 hC X n (hz P), map_sub] at h1
    simp only [prodGtIdentity_8] at h1
    rw [hasSumGtProdGt hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have hvImpl : v (P, j) = 0 := by
      by_contra hvImpl
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 hvImpl, rfl⟩)
    have h2 := (prodGtIffMul hC X n (hz P) 0 q).2 (by rw [hK]; simpa using hq2Impl P hS hPQ) (valuationSubringInProof_2 j)
      (by simp only [valuationSubringInProof_2]; omega)
    rw [h2, hvImpl]
