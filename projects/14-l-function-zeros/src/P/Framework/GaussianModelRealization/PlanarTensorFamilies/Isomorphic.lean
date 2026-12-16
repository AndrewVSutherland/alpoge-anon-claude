module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Loc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (Vleft)

structure PostCarrier_2 : Type 1 where
  L : Type
  X : L → Type
  [blankInProof_4 : Fintype L]
  [blankInProof_3 : DecidableEq L]
  [hFinitePlaceIdentity : ∀ l, Fintype (X l)]
  d : L → EuclideanPlane
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  hBlankEqZero : ∀ l, wt l (blank l) = 0

attribute [instance] PostCarrier_2.blankInProof_4 PostCarrier_2.blankInProof_3 PostCarrier_2.hFinitePlaceIdentity

inductive weierstrassCurveSubmodule (L : Type) : Type
  | o | z | t
  | hidImpl (l : L)
  deriving DecidableEq

namespace weierstrassCurveSubmodule
variable {L : Type}

def isomorphicImpl_2 (L : Type) : Option (Option (Option L)) ≃ weierstrassCurveSubmodule L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => hidImpl l
  invFun | o => none | z => some none | t => some (some none) | hidImpl l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (weierstrassCurveSubmodule L) := Fintype.ofEquiv _ (isomorphicImpl_2 L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : weierstrassCurveSubmodule L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (hidImpl l) := by
  rw [← (isomorphicImpl_2 L).prod_comp]
  simp [Fintype.prod_option, isomorphicImpl_2, mul_assoc]

@[reducible] def evalEqZero_3 (O Z K : Type) (X : L → Type) : weierstrassCurveSubmodule L → Type := weierstrassCurveSubmodule.rec O Z K X

def recInProof_4 {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, evalEqZero_3 O Z K X v :=
  weierstrassCurveSubmodule.rec a b k x

def encodeBound (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, evalEqZero_3 O Z K X v where
  toFun p := recInProof_4 p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (hidImpl l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem pointsNeMvPolynomial {O Z K : Type} {X : L → Type} (x : ∀ v, evalEqZero_3 O Z K X v) :
    ∃ a b k y, x = recInProof_4 a b k y :=
  ⟨_, _, _, _, ((encodeBound O Z K X).right_inv x).symm⟩

end weierstrassCurveSubmodule

def PostCarrier_2.surjectiveIffValuation (H : PostCarrier_2) (h s : ℝ) : weierstrassCurveSubmodule H.L → EuclideanPlane := weierstrassCurveSubmodule.rec 0 !₂[0, h] !₂[0, s] H.d

structure subringInProof_5 (H : PostCarrier_2) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [blankInProof_5 : Fintype O]
  [zMod_35 : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] subringInProof_5.blankInProof_5 subringInProof_5.zMod_35

namespace subringInProof_5
variable {H : PostCarrier_2} {K : Type} [Fintype K]

@[reducible] def recZMod (A : subringInProof_5 H K) (h s : ℝ) : kroneckerMapTraceEnd where
  V := weierstrassCurveSubmodule H.L
  X := weierstrassCurveSubmodule.evalEqZero_3 A.O A.Z K H.X
  hFinitePlaceIdentity := weierstrassCurveSubmodule.rec A.blankInProof_5 A.zMod_35 inferInstance H.hFinitePlaceIdentity
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.hidImpl l)
  y := H.surjectiveIffValuation h s
  wt := weierstrassCurveSubmodule.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  finsuppStrictBound := 0

variable {A B C : subringInProof_5 H K} {h s G : ℝ}

theorem recZModEqSum (A : subringInProof_5 H K) (h s : ℝ) (a b k x) :
    (A.recZMod h s).supportLeUniv (weierstrassCurveSubmodule.recInProof_4 a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  simp [kroneckerMapTraceEnd.supportLeUniv, weierstrassCurveSubmodule.sum_eq, weierstrassCurveSubmodule.recInProof_4]

theorem recZModIdentity (A : subringInProof_5 H K) (h s : ℝ) (a b k) :
    (A.recZMod h s).supportLeUniv (weierstrassCurveSubmodule.recInProof_4 a b k H.blank) = A.w a := by
  simp [recZModEqSum, H.hBlankEqZero]

def MeasureSubgroupEquivCondition (A B : subringInProof_5 H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem MeasureSubgroupEquivCondition.evalDistinct (hr : A.MeasureSubgroupEquivCondition B) (h s : ℝ) : (A.recZMod h s).ZXCondition (B.recZMod h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : weierstrassCurveSubmodule H.L) (x : ∀ v, weierstrassCurveSubmodule.evalEqZero_3 A.O A.Z K H.X v) (x' : ∀ v, weierstrassCurveSubmodule.evalEqZero_3 B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .hidImpl l => if x (.hidImpl l) = x' (.hidImpl l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (weierstrassCurveSubmodule.recInProof_4 a b k y) (weierstrassCurveSubmodule.recInProof_4 a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [weierstrassCurveSubmodule.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (prodIdentityLoc (H.surjectiveIffValuation h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
    let _ : ∀ v, Fintype (weierstrassCurveSubmodule.evalEqZero_3 B.O B.Z K H.X v) := (B.recZMod h s).hFinitePlaceIdentity
    have hl : ∀ p, weierstrassCurveSubmodule.encodeBound B.O B.Z K H.X p = weierstrassCurveSubmodule.recInProof_4 p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (weierstrassCurveSubmodule.encodeBound B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, weierstrassCurveSubmodule.recInProof_4]
  · intro x x' _ hNeInProof
    obtain ⟨a, b, k, y, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
    obtain ⟨a', b', k', y', rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x'
    rw [hM] at hNeInProof
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at hNeInProof with hk
      exacts [⟨hk, hNeInProof⟩, absurd rfl hNeInProof]
    rw [recZModEqSum, recZModEqSum]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem MeasureSubgroupEquivCondition.iteMulIteNeRightIff (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.MeasureSubgroupEquivCondition B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' hNeInProof => ?_⟩
  obtain rfl : f a = a' := by simpa using hNeInProof
  exact hw a

@[reducible] def add (A B : subringInProof_5 H K) : subringInProof_5 H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => subringInProof_5.add

omit [Fintype K] in
theorem MeasureSubgroupEquivCondition.elimSumSumType (hr : A.MeasureSubgroupEquivCondition B) (C : subringInProof_5 H K) : (A ⊞ C).MeasureSubgroupEquivCondition (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') hNeInProof <;> simp [I] at hNeInProof ⊢
    · exact hw a a' hNeInProof
    · simp [hNeInProof]

omit [Fintype K] in
theorem swapLeRfl (A B : subringInProof_5 H K) : (A ⊞ B).MeasureSubgroupEquivCondition (B ⊞ A) :=
  MeasureSubgroupEquivCondition.iteMulIteNeRightIff Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem equivSumAssoc (A B C : subringInProof_5 H K) : ((A ⊞ B) ⊞ C).MeasureSubgroupEquivCondition (A ⊞ B ⊞ C) :=
  MeasureSubgroupEquivCondition.iteMulIteNeRightIff (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem equivSumAssoc_2 (A B C : subringInProof_5 H K) : (A ⊞ B ⊞ C).MeasureSubgroupEquivCondition ((A ⊞ B) ⊞ C) :=
  MeasureSubgroupEquivCondition.iteMulIteNeRightIff (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem inlLeRfl_2 (A B : subringInProof_5 H K) : A.MeasureSubgroupEquivCondition (A ⊞ B) :=
  MeasureSubgroupEquivCondition.iteMulIteNeRightIff Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
