module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LeSelfPowPowPos
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Max
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

section CoeffCondition
variable {G : ℕ → ℕ}

private theorem xLePow_58 {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem cLePow_12 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.powBoundInProof_54 b)

private theorem addLeMax_61 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.add_memInProof (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem mulLeMax_24 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.mulLeMax (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem powLeMax_38 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.derivIdealSheafIterate_pow_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem maxBound_157 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem addBound_4 : m + 2 ≤ G^[4] S :=
  hG.up (addLeMax_61 hG (xLePow_58 hm)
    (cLePow_12 hG (by norm_num) S)) (by norm_num)

private theorem effectiveFormLePow_2 : EffectiveFormImpl.effectiveForm m ≤ G^[6] S :=
  have h := addBound_4 hG hm
  hG.up (powLeMax_38 hG h (powLeMax_38 hG h h)) (by norm_num)

private theorem effectiveFormLePow_6 : EffectiveFormImpl.effectiveForm_4 G m ≤ G^[9] S :=
  hG.powBoundInProof_4 (hG.powBoundInProof_4 (hG.powBoundInProof_4 (effectiveFormLePow_2 hG hm)))

private theorem effectiveFormLePow_7 : EffectiveFormImpl.effectiveForm_4 G m + 1 ≤ G^[10] S :=
  hG.up (addLeMax_61 hG (effectiveFormLePow_6 hG hm) (cLePow_12 hG (by norm_num) S))
    (by norm_num)

private theorem effectiveFormLePow_4 {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (EffectiveFormImpl.effectiveForm_4 G m + 1) ≤ G^[11] S :=
  hG.up (mulLeMax_24 hG (mulLeMax_24 hG (cLePow_12 hG hc S)
    (powLeMax_38 hG ((addBound_4 hG hm).trans' (by omega))
      (cLePow_12 hG (by norm_num) S))) (effectiveFormLePow_7 hG hm)) (by norm_num)

private theorem effectiveFormLePow_9 : EffectiveFormImpl.effectiveForm_3 G m ≤ G^[11] S :=
  effectiveFormLePow_4 hG hm (by norm_num)

private theorem effectiveFormLePow_5 : EffectiveFormImpl.maxInProof_38 G m ≤ G^[13] S :=
  hG.up (addLeMax_61 hG (hG.powBoundInProof_4 (effectiveFormLePow_9 hG hm))
    (hG.powBoundInProof_4 (maxBound_157 hG (effectiveFormLePow_2 hG hm) (hG.powBoundInProof_4 (effectiveFormLePow_2 hG hm)))))
    (by norm_num)

private theorem effectiveFormLePow_3 : EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G) m ≤ G^[15] S := by
  have h : EffectiveFormImpl.maxInProof_38 G m + 1 ≤ G^[14] S :=
    hG.up (addLeMax_61 hG (effectiveFormLePow_5 hG hm) (cLePow_12 hG (by norm_num) S))
      (by norm_num)
  exact hG.up (maxBound_157 hG (xLePow_58 hm) (powLeMax_38 hG h h))
    (by norm_num)

private theorem effectiveFormLePow_8 {d : ℕ} (hd : d ≤ S) :
    EffectiveFormImpl.effectiveForm_8 G (Arithmetic.V.EffectiveForm.atSum G) m d ≤ G^[99] S := by
  have hc : Arithmetic.V.EffectiveForm.atSum G (EffectiveFormImpl.effectiveForm_3 G m) d ≤ G^[13] S :=
    hG.up (hG.powBoundInProof_4 (addLeMax_61 hG (effectiveFormLePow_9 hG hm) (xLePow_58 hd)))
      (by norm_num)
  have hq : (EffectiveFormImpl.effectiveForm_4 G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (powLeMax_38 hG (addLeMax_61 hG
      (addLeMax_61 hG (effectiveFormLePow_6 hG hm) (xLePow_58 hm))
      (cLePow_12 hG (by norm_num) S)) (cLePow_12 hG (by norm_num) S))
      (by norm_num)
  have he : (EffectiveFormImpl.effectiveForm_4 G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (mulLeMax_24 hG hq (addLeMax_61 hG (xLePow_58 hd)
      (cLePow_12 hG (by norm_num) S))) (by norm_num)
  exact hG.up (mulLeMax_24 hG (effectiveFormLePow_4 hG hm (by norm_num))
    (addLeMax_61 hG hc he)) (by norm_num)

private theorem addLePow_199 {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (mulLeMax_24 hG (mulLeMax_24 hG (addLeMax_61 hG
    (xLePow_58 hg) (cLePow_12 hG (by norm_num) S))
    (hG.powBoundInProof_4 (xLePow_58 hm))) (xLePow_58 hd)) (by norm_num)

end CoeffCondition

private theorem effectiveFormLePow {G : ℕ → ℕ} (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (m B : ℕ) :
    EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G) m + B ≤ G^[99] (m + B) :=
  hG.up (addLeMax_61 hG (effectiveFormLePow_3 hG (Nat.le_add_right m B))
    (xLePow_58 (Nat.le_add_left B m))) (by norm_num)

theorem effectiveFormLeArithmetic {G G' : ℕ → ℕ} (hJImpl : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G') (g d j : ℕ) (hj : j ≤ g + 1) :
    EffectiveFormImpl.effectiveForm_8 G (Arithmetic.V.EffectiveForm.atSum G) ((EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G))^[j] (EffectiveFormImpl.arithmeticAbelianHeights_6 g))
        d ≤ Arithmetic.V.EffectiveForm.atSum G' g d ∧
      (g + 2) * G ((EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G))^[j] (EffectiveFormImpl.arithmeticAbelianHeights_6 g)) * d ≤
        Arithmetic.V.EffectiveForm.atSum G' g d := by
  have hG := hJImpl.1
  set m := (EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G))^[j] (EffectiveFormImpl.arithmeticAbelianHeights_6 g)
  have key : G^[99] (m + (g + d)) ≤ Arithmetic.V.EffectiveForm.atSum G' g d := by
    refine (hG.powLeEffectiveForm (n := j)
      (x := fun i => (EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G))^[i] (EffectiveFormImpl.arithmeticAbelianHeights_6 g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.jumpLeRoot 1 3 (g + d)).trans (hJImpl.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.addLeMax 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (addLeMax_61 hG (powLeMax_38 hG (addLeMax_61 hG
        (xLePow_58 (Nat.le_add_right g d)) (cLePow_12 hG (by norm_num) _))
        (cLePow_12 hG (by norm_num) _)) (xLePow_58 le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact effectiveFormLePow hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(effectiveFormLePow_8 hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (addLePow_199 hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end Corollaries.GeneratedCotangent
