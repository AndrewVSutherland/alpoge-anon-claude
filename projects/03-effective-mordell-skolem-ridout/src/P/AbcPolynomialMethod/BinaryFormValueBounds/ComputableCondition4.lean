module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition2
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableCondition5

@[expose] public section

noncomputable section
namespace Arithmetic.Roth

theorem computableGt_179 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => factorialInProof_37 (n a) (d a) (t a) := by
  have hr : Computable fun a => arithmeticRoth_23 (n a) (d a) (t a) :=
    coeffMemW (coeffMemW (coeffMemW (computableGtC 2) hn) (coeffIdentity hd (computableGtC 1))) (coeffIdentity ht (computableGtC 1))
  have hν : Computable fun a => arithmeticRoth_24 (d a) (t a) :=
    coeffMemW (coeffIdentity (coeffMemW (computableGtC 3) hd) (computableGtC 4)) (coeffIdentity ht (computableGtC 1))
  have hr2Impl : Computable fun a => arithmeticRoth_23 (n a) (d a) (t a) ^ 2 := computableGtPow hr (computableGtC 2)
  exact coeffIdentity (coeffIdentity (coeffMemW (coeffIdentity hr2Impl (computableGtC 1))
      (coeffIdentity (coeffIdentity (computableGtFactorial_8 hn hd ht)
        (computableGtPow (coeffIdentity (coeffIdentity hd (coeffMemW (computableGtC 2) hν)) (computableGtC 2)) (computableGtC 8))) (computableGtC 1)))
    (coeffMemW (computableGtC 2) hr2Impl)) (computableGtC 7)

theorem computableGt_188 {α : Type} [Primcodable α] {B : ℕ → ℕ} (cBImpl : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => factorialInProof_72 B (n a) (d a) (t a) := by
  have hk := computableGt_179 hn hd ht
  have hB : Computable fun a => B (factorialInProof_37 (n a) (d a) (t a)) := cBImpl.comp hk
  have hL : Computable fun a =>
      arithmeticRoth_10 (B (factorialInProof_37 (n a) (d a) (t a))) (B (factorialInProof_37 (n a) (d a) (t a)))
        (factorialInProof_37 (n a) (d a) (t a)) :=
    coeffMemW (coeffIdentity (coeffIdentity hB hB) (computableGtC 1)) (computableGtPow (coeffIdentity hk (computableGtC 1)) (computableGtC 2))
  exact coeffMemW (coeffIdentity hL (computableGtC 1)) (computableGtPow (coeffIdentity hd (computableGtC 2)) (computableGtC 2))

theorem computableCondition_18 : ComputableCondition_123 := by
  intro B cBImpl
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computableGt_188 cBImpl h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hd2Impl : Computable fun a : ℕ × ℕ => a.1 + 2 := coeffIdentity hd (computableGtC 2)
  have hN : Computable fun a : ℕ × ℕ => logInProof_29 (a.1 + 2) a.2 :=
    coeffIdentity (coeffMemW (coeffMemW (computableGtC 12) (coeffIdentity (primrecLog.to_comp.comp hd2Impl) (computableGtC 1)))
      (computableGtPow (coeffIdentity ht (computableGtC 1)) (computableGtC 2))) (computableGtC 2)
  have hT : Computable fun a : ℕ × ℕ => arithmeticRoth_9 a.2 := coeffIdentity (coeffMemW (computableGtC 12) ht) (computableGtC 11)
  exact coeffIdentity (coeffMemW (coeffIdentity hd (computableGtC 6)) (coeffIdentity (computableGt_188 cBImpl hN hd2Impl hT)
      (coeffMemW (coeffMemW (computableGtC 8) (coeffIdentity hd (computableGtC 4))) (coeffIdentity ht (computableGtC 1)))))
    (coeffMemW (coeffMemW (computableGtC 6) (coeffIdentity ht (computableGtC 1))) hN)

end Arithmetic.Roth
