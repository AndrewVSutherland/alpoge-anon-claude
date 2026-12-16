module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import P.Framework.TensorValuations.LabelledTensors.AsIdealEqP
import P.Framework.TensorValuations.LabelledTensors.MatrixEqAeval

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem PolynomialCoeffCondition.sumIdentity_141 (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, PolynomialCoeffCondition A e S T → tensorPower n S = ∑ j, applyTensorMaps (B j) (tensorPower n T) := by
  refine ⟨ProdIteEqNatDegreeProdLeTheory.asIdealEqP A, fun n => ⟨fun j v a b => (if v = o then (ProdIteEqNatDegreeProdLeTheory.zeroLocusNeEval j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (ProdIteEqNatDegreeProdLeTheory.existsIdealMvPolynomial j), fun j v hvImpl a ha x y => by simp [hvImpl, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, ProdIteEqNatDegreeProdLeTheory.evalGt_10 h n x]
  exact Finset.sum_congr rfl fun j _ => (ProdIteEqNatDegreeProdLeTheory.mulIdentity_307 o _ _ _ x).symm

theorem TensorValuation.valueNonnegPolynomialLe {P : Type} (F : TensorValuation P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : PolynomialCoeffCondition A e S T) (y : V → P) : F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.const S y fun u => isEmptyElim u).le.trans (F.valueNonneg_3 _)
  obtain ⟨D, hD⟩ := PolynomialCoeffCondition.sumIdentity_141 A e o
  refine ProdIteEqNatDegreeProdLeTheory.aLeB_9 D (F.valueNonneg_17 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, applyTensorMaps (B j) (tensorPower n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.valueNonneg_3 _) (mul_nonneg (F.valueNonneg_17 y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.infinitePlaceLeLogHeight (fun j => applyTensorMaps (B j) (tensorPower n T)) y (fun j _ => F.finrankBound ⟨B j, fun _ => rfl⟩ y) h0

def recGt {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem recGtIdentity [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        PolynomialCoeffCondition A e (recGt S q c T)
          (tensorKroneckerProduct T (equalityTensor (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨ProdIteEqNatDegreeProdLeTheory.prodIteMemEq (insert q S) (ProdIteEqNatDegreeProdLeTheory.matrixEqAeval _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v hvImpl a b => by simp [ProdIteEqNatDegreeProdLeTheory.prodIteMemEq, hvImpl],
    fun T hT x i hi => ?_⟩
  rw [ProdIteEqNatDegreeProdLeTheory.sumMulSumOfInjective (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [recGt, h0]
  rw [ProdIteEqNatDegreeProdLeTheory.cardEqPow_3 hq hs c x (hT _ h0) rfl hi]
  simp only [recGt]
  split_ifs <;> simp_all

private def neOfMemOfNotMem {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem polynomialBound_48 {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : neOfMemOfNotMem S q c T ≠ 0) :
    F.val (labelledTensor (neOfMemOfNotMem S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (labelledTensor T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := recGtIdentity (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.valueNonnegPolynomialLe (hA T fun x hx u hu v hvImpl => congrArg e (hc x hx u hu v hvImpl)) y
  have hu : equalityTensor (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [equalityTensor] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : IsRationalTensorRestriction (tensorKroneckerProduct (neOfMemOfNotMem S q c T) (equalityTensor (A := Fin (Fintype.card M)) S))
      (recGt S q (fun v x => e (c v x)) T) :=
    IsRationalTensorRestriction.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [tensorKroneckerProduct, neOfMemOfNotMem, recGt, equalityTensor, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.mulLeMax T (equalityTensor (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.logCard_2, Fintype.card_fin] at h1 h2
  linarith [F.finrankBound hr y]

private theorem logBound_335 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem polynomialBound_27 {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : neOfMemOfNotMem S q c T ≠ 0) :
    F.val (labelledTensor (neOfMemOfNotMem S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (labelledTensor T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine ProdIteEqNatDegreeProdLeTheory.aLeB_2
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : tensorPower n (neOfMemOfNotMem S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : IsRationalTensorRestriction (tensorPower n (neOfMemOfNotMem S q c T))
      (neOfMemOfNotMem S q (fun v (x : Fin n → X v) i => c v (x i)) (tensorPower n T)) :=
    IsRationalTensorRestriction.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [tensorPower, neOfMemOfNotMem, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := polynomialBound_48 F (tensorPower n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v hvImpl => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hvImpl)
    hq (hr.lamNeZero hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.finrankBound hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (logBound_335 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.valueNonneg_17 fun v : (insert q S : Finset V) => y v)
  linarith

theorem TensorValuation.polynomialBound {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (labelledTensor (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (labelledTensor T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (labelledTensor (neOfMemOfNotMem S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.isEmptyOrNonemptyZeroDivLe fun _ ⟨v, hvImpl⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hvImpl⟩
  by_cases h0 : neOfMemOfNotMem S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.valueNonneg_3 (labelledTensor T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.finrankBound (IsRationalTensorRestriction.intermediateFieldGt (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [neOfMemOfNotMem, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [neOfMemOfNotMem, e]
  · linarith [polynomialBound_27 F T y hS hc hq h0]

end ArithmeticProofFramework
