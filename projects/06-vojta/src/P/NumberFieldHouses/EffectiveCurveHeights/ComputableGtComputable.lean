import P.NumberFieldHouses.EffectiveCurveHeights.ComputableCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

namespace Arithmetic.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computableGtSub (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem primrecFactorial : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computableGtFactorial_19 (hf : Computable f) : Computable fun a => (f a).factorial :=
  primrecFactorial.to_comp.comp hf
end

private theorem computableGt_8 : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem computableGt_20 : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem polynomialNeEval : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computableGt_268 : Computable fun q : ℕ × ℕ × ℕ => algebraMapNeZero q.1 q.2.1 := by
  unfold algebraMapNeZero submoduleInProof_26
  exact coeffIdentity (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) computableGt_8) (computableGtPow computableGt_20 (computableGtC 2))) (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 2)))
    (coeffMemW (coeffMemW (computableGtC 2) computableGt_8) (computableGtSub computableGt_20 (computableGtC 1)))

private theorem computableGt_193 : Computable fun q : ℕ × ℕ × ℕ => factorialInProof_14 q.1 q.2.1 q.2.2 := by
  unfold factorialInProof_14
  exact coeffIdentity (coeffMemW (computableGtFactorial_19 computableGt_20) (computableGtPow (coeffMemW (coeffMemW (coeffIdentity computableGt_20 (computableGtC 1)) (coeffIdentity computableGt_20 (computableGtC 2)))
    (computableGtPow (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 1)) (computableGtC 2))) (coeffMemW computableGt_20 (coeffIdentity computableGt_20 (computableGtC 1))))) (coeffMemW computableGt_20 (coeffIdentity computableGt_20 (computableGtC 1)))

private theorem computableGt_159 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_77 q.1 q.2.1 q.2.2 := by
  unfold arithmeticInProof_77
  exact coeffIdentity polynomialNeEval (coeffMemW computableGt_20 (coeffMemW computableGt_8 (computableGtSub computableGt_20 (computableGtC 1))))

private theorem computableGt_124 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_73 q.1 q.2.1 q.2.2 := by
  unfold arithmeticInProof_73
  exact coeffMemW (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 2)) (coeffIdentity (coeffIdentity computableGt_159 polynomialNeEval) (computableGtC 2))

private theorem computableGt_210 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_74 q.1 q.2.1 := by
  unfold arithmeticInProof_74
  exact coeffIdentity (coeffMemW computableGt_20 (computableGtSub (coeffMemW computableGt_8 computableGt_20) (computableGtC 1))) (coeffMemW computableGt_20 (coeffMemW computableGt_8 (computableGtSub computableGt_20 (computableGtC 1))))

private theorem computableGt_258 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_36 q.1 q.2.1 := by
  unfold arithmeticInProof_36
  exact coeffMemW (coeffMemW (computableGtC 64) (computableGtPow (coeffIdentity computableGt_20 (computableGtC 1)) (computableGtC 6))) (computableGtPow (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 1)) (computableGtC 4))

private theorem computableGt_289 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_61 q.1 q.2.1 := by
  unfold arithmeticInProof_61
  exact coeffIdentity (coeffMemW (coeffIdentity (computableGtSub computableGt_20 (computableGtC 1)) (computableGtC 1)) (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 1)))
    (coeffMemW (coeffIdentity (coeffMemW (computableGtC 2) computableGt_20) (computableGtC 1)) (coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) computableGt_8) computableGt_20) (computableGtC 1)))

private theorem computableGt_240 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_63 q.1 q.2.1 := by
  unfold arithmeticInProof_63
  exact coeffIdentity (coeffMemW (coeffIdentity (computableGtSub computableGt_20 (computableGtC 1)) (computableGtC 1)) (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 1)))
    (coeffMemW (coeffIdentity (computableGtSub computableGt_20 (computableGtC 1)) (computableGtC 1)) (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 1)))

private theorem computableGt_234 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_31 q.1 q.2.1 q.2.2 := by
  unfold arithmeticInProof_31
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    coeffMemW (coeffIdentity (coeffMemW (computableGtC 3) computableGt_20) (computableGtC 1)) (coeffIdentity (coeffMemW (coeffMemW (computableGtC 3) computableGt_8) computableGt_20) (computableGtC 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    coeffMemW (coeffIdentity (coeffMemW (computableGtC 2) computableGt_20) (computableGtC 1)) (coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) computableGt_8) computableGt_20) (computableGtC 1))
  exact coeffIdentity (coeffMemW (coeffMemW polynomialNeEval (coeffIdentity h3 computableGt_289)) (coeffIdentity (coeffIdentity (coeffIdentity computableGt_258 h3) computableGt_289) (computableGtC 3)))
    (coeffMemW (coeffMemW polynomialNeEval (coeffIdentity h2 computableGt_240)) (coeffIdentity (coeffIdentity (coeffIdentity computableGt_258 h2) computableGt_240) (computableGtC 3)))

theorem computableGtComputable_5 : ComputableCondition_104 := by
  intro isAdicCompleteIdeal hcqImpl
  have hr := computableGt_193
  have hm : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_33 factorialInProof_14 q.1 q.2.1 q.2.2 := by
    unfold arithmeticInProof_33
    exact coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW hr (coeffIdentity (coeffIdentity (computableGtC 1) computableGt_20) computableGt_124)) (computableGtC 1)) computableGt_159) computableGt_124
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) isAdicCompleteIdeal q.1 q.2.1 q.2.2 := by
    unfold arithmeticInProof_44
    exact coeffIdentity hm (coeffMemW hcqImpl (coeffIdentity hm (computableGtC 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_38 factorialInProof_14 q.1 q.2.1 q.2.2 := by
    unfold arithmeticInProof_38
    exact coeffMemW (coeffMemW polynomialNeEval (coeffIdentity (coeffMemW (computableGtC 2) computableGt_210) (computableGtC 2)))
      (coeffIdentity (coeffIdentity (coeffMemW hr (coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW computableGt_8 computableGt_20) computableGt_20) computableGt_8) (computableGtC 6))) (coeffMemW (computableGtC 2) computableGt_210)) (computableGtC 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_14) arithmeticInProof_31 q.1 q.2.1 q.2.2 := by
    unfold arithmeticInProof_26
    exact coeffIdentity hg computableGt_234
  have h5 : Computable fun q : ℕ × ℕ × ℕ => arithmeticAbelianHeights_9 factorialInProof_14 q.1 q.2.1 q.2.2 := by
    unfold arithmeticAbelianHeights_9
    exact coeffMemW polynomialNeEval (coeffIdentity (coeffIdentity (computableGtC 1) (coeffMemW (computableGtC 4) (coeffMemW computableGt_20 (coeffMemW computableGt_8 (computableGtSub computableGt_20 (computableGtC 1))))))
      (coeffMemW (computableGtC 2) (coeffMemW hr (coeffIdentity computableGt_20 (computableGtC 1)))))
  unfold arithmeticFactorial arithmeticInProof_8
  exact coeffMemW (coeffMemW (coeffIdentity h1 (computableGtC 1)) (coeffIdentity (coeffIdentity h3 h5) (computableGtC 1))) (coeffIdentity (coeffMemW (computableGtC 4) computableGt_268) (computableGtC 4))

end Arithmetic.D
