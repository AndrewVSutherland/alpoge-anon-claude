import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCompletionCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.CompletionCondition

open MvPolynomial

namespace CharZeroPiFinsetCondition

variable {L : Type} [Field L] {ι : Type} [Fintype ι]

def mvPolynomialInProof_60 (w : ι → L) : MvPolynomial ι L := ∑ a, C (w a) * X a

theorem evalIdentity_159 (w x : ι → L) : eval x (mvPolynomialInProof_60 w) = ∑ a, w a * x a := by
  simp [mvPolynomialInProof_60]

theorem mvPolynomialNeZero_56 {w : ι → L} (hw : w ≠ 0) : mvPolynomialInProof_60 w ≠ 0 := by
  classical
  intro h
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hw
  apply hb
  have := congrArg (eval (Pi.single b 1)) h
  simpa [evalIdentity_159, Pi.single_apply] using this

theorem mvPolynomialLeOne_53 (w : ι → L) (i : ι) : (mvPolynomialInProof_60 w).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [degreeOf_X]
  split_ifs <;> omega

end CharZeroPiFinsetCondition

open CharZeroPiFinsetCondition in
theorem algebraMapInjective_2 : CharZeroPiFinsetCondition := by
  classical
  intro K L _ _ _ ι _ m s c hc h0
  let e : K ↪ L := ⟨algebraMap K L, (algebraMap K L).injective⟩
  let P : MvPolynomial ι L := ∏ w ∈ c, mvPolynomialInProof_60 w
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw =>
    mvPolynomialNeZero_56 fun h => h0 (h ▸ hw)
  have hdegImpl : ∀ i, P.degreeOf i < (Finset.univ.map (s.trans e)).card := fun i => by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((degreeOf_prod_le i c _).trans ?_)
    exact (Finset.sum_le_card_nsmul c _ 1 fun w _ => mvPolynomialLeOne_53 w i).trans (by simpa using hc)
  by_contra hNeInProof
  push Not at hNeInProof
  refine hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Finset.univ.map (s.trans e)) hdegImpl fun x hx => ?_)
  choose u hu using fun a => Finset.mem_map.mp (hx a)
  obtain ⟨w, hw, hzeroImpl⟩ := hNeInProof u
  rw [map_prod]
  refine Finset.prod_eq_zero hw ?_
  rw [evalIdentity_159]
  rw [← hzeroImpl]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← (hu a).2]
  rfl

end Arithmetic.TangentFormHeights.CompletionCondition
