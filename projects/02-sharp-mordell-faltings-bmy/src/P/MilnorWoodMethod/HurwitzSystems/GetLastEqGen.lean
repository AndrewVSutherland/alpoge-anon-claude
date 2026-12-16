import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.ForAllDataCondition_3.MapEqNilIffSomeOrTheory
open Arithmetic.MilnorWood.Order Arithmetic.MilnorWood.TranspositionSystems

variable {d : ℕ}

private lemma genEqOrder (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma genEqG (x : Fin d) (g : DualNumberInProof d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, genEqOrder, one_mul]

private lemma oneIdentity_66 : matrixNeNatAbs ([] : List (Fin d)) = 1 := by simp [matrixNeNatAbs]

private lemma genIdentity_3 (x : Fin d) (l : List (Fin d)) : matrixNeNatAbs (x :: l) = gen x * matrixNeNatAbs l := by
  simp [matrixNeNatAbs]

private lemma mulIdentity_80 (l m : List (Fin d)) : matrixNeNatAbs (l ++ m) = matrixNeNatAbs l * matrixNeNatAbs m := by
  simp [matrixNeNatAbs]

private lemma polynomialIdentityIdentity_24 (x : Fin d) (l : List (Fin d)) :
    toFunInvFun (x :: l) = polynomialIdentity_2 (some x) l.head? + toFunInvFun l := by
  cases l <;> rfl

private def inlBound_2 (a b i : Fin d) : Fin d := if i = a then b else a

private def arithmeticInProof_311 (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma arithmeticEqOne_2 (b : Fin d) : arithmeticInProof_311 b (some b) = 1 := by simp [arithmeticInProof_311]

private lemma arithmeticEqZero_2 {a b : Fin d} (h : a ≠ b) : arithmeticInProof_311 b (some a) = 0 := by
  simp [arithmeticInProof_311, h]

private lemma inlBoundEqB (a b : Fin d) : inlBound_2 a b a = b := by simp [inlBound_2]

private lemma inlBoundEqA {a b : Fin d} (h : a ≠ b) : inlBound_2 a b b = a := by
  simp [inlBound_2, Ne.symm h]

private lemma polynomialIdentityEqOne_8 {a b : Fin d} (hab : (b : ℕ) = a + 1) : polynomialIdentity_2 (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma polynomialIdentityIdentity_79 {a b : Fin d} (hab : (b : ℕ) = a + 1) : polynomialIdentity_2 (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma getLastIdentity {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : KillingFormToSubmoduleCondition l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : toFunInvFun l = arithmeticInProof_311 b l.getLast? - arithmeticInProof_311 b l.head? := by
  have hNeInProof : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [toFunInvFun, arithmeticInProof_311]
  | cons x t ih =>
    cases t with
    | nil => simp [toFunInvFun, arithmeticInProof_311]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [polynomialIdentityIdentity_24, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [polynomialIdentityEqOne_8 hab, arithmeticEqOne_2, arithmeticEqZero_2 hNeInProof]; ring
      · rw [polynomialIdentityIdentity_79 hab, arithmeticEqOne_2, arithmeticEqZero_2 hNeInProof]; ring
      · exact absurd rfl h'.1

private lemma inlBoundIdentity_4 {a b : Fin d} (hNeInProof : a ≠ b) : ∀ l : List (Fin d), KillingFormToSubmoduleCondition l → (∀ i ∈ l, i = a ∨ i = b) →
    KillingFormToSubmoduleCondition (l.map (inlBound_2 a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := inlBoundIdentity_4 hNeInProof (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [inlBoundEqB, inlBoundEqA hNeInProof]; exact Ne.symm hNeInProof
      · rw [inlBoundEqB, inlBoundEqA hNeInProof]; exact hNeInProof
      · exact absurd rfl h'.1

private lemma iIdentity_17 {a b : Fin d} (hNeInProof : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (inlBound_2 a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [inlBoundEqB]; exact Or.inr rfl
  · rw [inlBoundEqA hNeInProof]; exact Or.inl rfl

private lemma genEqInlBound {a b : Fin d} (hNeInProof : a ≠ b) (φ : MulAut (DualNumberInProof d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (matrixNeNatAbs l) * gen b = matrixNeNatAbs (l.map (inlBound_2 a b))
  | [], _ => by simp [oneIdentity_66, genEqOrder]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (inlBound_2 a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, inlBoundEqB, mul_assoc, genEqG]
        · rw [hb, inlBoundEqA hNeInProof]; simp only [mul_assoc, genEqG, genEqOrder, mul_one]
      rw [genIdentity_3, map_mul, List.map_cons, genIdentity_3,
        ← genEqInlBound hNeInProof φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, genEqG]

theorem getLastEqGen (hN : MvPolynomialHouseExpHouseData) (hB : AnalyticOnNhdSubfieldCondition) {a b : Fin d}
    (φ : MulAut (Order.DualNumberInProof d)) (hφ : EquivSwapCondition a b φ) (x : Order.DualNumberInProof d) (hl : ∀ i ∈ existsNumberFieldFinrank x, i = a ∨ i = b) :
    ((existsNumberFieldFinrank x).head? = some b → epsilonInProof (gen b * φ x) = epsilonInProof x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((existsNumberFieldFinrank x).getLast? = some b → epsilonInProof (φ x * gen b) = epsilonInProof x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((existsNumberFieldFinrank x).head? = some b → (existsNumberFieldFinrank x).getLast? = some b →
      epsilonInProof (gen b * φ x * gen b) = epsilonInProof x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have hNeInProof : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : KillingFormToSubmoduleCondition (existsNumberFieldFinrank x) ∧ matrixNeNatAbs (existsNumberFieldFinrank x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : epsilonInProof x = toFunInvFun (existsNumberFieldFinrank x) := rfl
  generalize existsNumberFieldFinrank x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have hLinearIndependentEqBy_2 : ∀ l, KillingFormToSubmoduleCondition l → (∀ i ∈ l, i = a ∨ i = b) →
      epsilonInProof (matrixNeNatAbs l) = arithmeticInProof_311 b l.getLast? - arithmeticInProof_311 b l.head? := fun l h hp => by
    rw [(hB d).1 l h, getLastIdentity hab l h hp]
  have honeImpl : ∀ l : List (Fin d), KillingFormToSubmoduleCondition l → matrixNeNatAbs l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, oneIdentity_66⟩
  have hconj : gen b * φ x * gen b = matrixNeNatAbs (r.map (inlBound_2 a b)) := by rw [← hx]; exact genEqInlBound hNeInProof φ ha hb r hl
  rw [hwx, getLastIdentity hab r hr hl]
  have hy1 : gen b * φ x = matrixNeNatAbs (r.map (inlBound_2 a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), genEqOrder, mul_one]
  have hy2 : φ x * gen b = gen b * matrixNeNatAbs (r.map (inlBound_2 a b)) := by
    rw [← hconj]; simp only [mul_assoc, genEqG]
  have hMLeR_2 := inlBoundIdentity_4 hNeInProof r hr hl
  have hmp := iIdentity_17 hNeInProof r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨tendstoGtAtTop, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : tendstoGtAtTop ≠ [] := by rintro rfl; simp at hh; exact hNeInProof hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ tendstoGtAtTop, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have hGetLastIdentity_2 : tendstoGtAtTop.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have hGetLast : tendstoGtAtTop.head? = some b := by
        cases tendstoGtAtTop with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, mulIdentity_80, List.map_singleton, inlBoundEqB, mul_assoc, genIdentity_3, oneIdentity_66,
        mul_one, genEqOrder, mul_one]
      have hm0 := inlBoundIdentity_4 hNeInProof tendstoGtAtTop hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [hLinearIndependentEqBy_2 _ hm0 (iIdentity_17 hNeInProof tendstoGtAtTop hp0), List.getLast?_map, List.head?_map, hGetLastIdentity_2, hGetLast]
        simp only [hh, Option.map_some, inlBoundEqA hNeInProof, arithmeticEqOne_2, arithmeticEqZero_2 hNeInProof]
        norm_num
      · exact (List.map_eq_nil_iff.mp (honeImpl _ hm0 e)) |> hr0
    ·
      have hred : KillingFormToSubmoduleCondition ((tendstoGtAtTop ++ [z]).map (inlBound_2 a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨hMLeR_2, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, inlBoundEqA hNeInProof, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact hNeInProof
      have hw := hLinearIndependentEqBy_2 _ hred (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [mulIdentity_80, genIdentity_3, oneIdentity_66, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          inlBoundEqA hNeInProof, Option.some_or, arithmeticEqOne_2, arithmeticEqZero_2 hNeInProof]
        norm_num
      · have e' : matrixNeNatAbs ((tendstoGtAtTop ++ [z]).map (inlBound_2 a z) ++ [z]) = 1 := by
          rw [mulIdentity_80, genIdentity_3, oneIdentity_66, mul_one]; exact e
        simpa using honeImpl _ hred e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact hNeInProof hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have hGetLast_2 : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have hGetLastIdentity : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, inlBoundEqB, genIdentity_3, genEqG]
      have hm1 := inlBoundIdentity_4 hNeInProof r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [hLinearIndependentEqBy_2 _ hm1 (iIdentity_17 hNeInProof r1 hp1), List.getLast?_map, List.head?_map, hGetLastIdentity, hGetLast_2]
        simp only [hl', Option.map_some, inlBoundEqA hNeInProof, arithmeticEqOne_2, arithmeticEqZero_2 hNeInProof]
        norm_num
      · exact (List.map_eq_nil_iff.mp (honeImpl _ hm1 e)) |> hr1
    ·
      have hred : KillingFormToSubmoduleCondition (z :: (z :: r1).map (inlBound_2 a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, hMLeR_2⟩
        simp only [List.map_cons, List.head?_cons, inlBoundEqA hNeInProof, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm hNeInProof
      refine ⟨?_, fun e => ?_⟩
      · rw [← genIdentity_3, (hB d).1 _ hred, polynomialIdentityIdentity_24, getLastIdentity hab _ hMLeR_2 hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, inlBoundEqA hNeInProof, polynomialIdentityIdentity_79 hab,
          arithmeticEqOne_2, arithmeticEqZero_2 hNeInProof]
        norm_num
      · rw [← genIdentity_3] at e
        simpa using honeImpl _ hred e
  · rw [hconj]
    have hw := hLinearIndependentEqBy_2 _ hMLeR_2 hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, inlBoundEqA hNeInProof, arithmeticEqZero_2 hNeInProof, arithmeticEqOne_2]
      norm_num
    · have := honeImpl _ hMLeR_2 e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.ForAllDataCondition_3.MapEqNilIffSomeOrTheory
