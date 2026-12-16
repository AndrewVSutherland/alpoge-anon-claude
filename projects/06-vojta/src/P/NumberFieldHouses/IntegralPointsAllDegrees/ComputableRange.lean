import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem coeffIdentity (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGtSub (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGtPow (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem primrecFactorial : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem computableGt_8 : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem computableGt_20 : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem computableGtPow_13 {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computableGtAdd_16 : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  coeffIdentity (coeffIdentity computableGt_8 computableGt_20) (computableGtC 2)

private theorem computableGt_230 : Computable fun p : ℕ × ℕ => primeWittVector_2 p.1 p.2 := by
  unfold primeWittVector_2 algebraMapNeZero Arithmetic.D.submoduleInProof_26
  exact coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) computableGt_8) (computableGtPow computableGt_20 2)) (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 2)))
    (coeffMemW (coeffMemW (computableGtC 2) computableGt_8) (computableGtSub computableGt_20 (computableGtC 1)))) (coeffMemW (coeffMemW (computableGtC 100) (computableGtPow computableGt_8 2)) (computableGtPow computableGt_20 4))) (computableGtC 5)

private theorem computableGtFactorial_9 :
    Computable fun p : ℕ × ℕ => factorialInProof_14 p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := coeffMemW computableGt_20 (coeffIdentity computableGt_20 (computableGtC 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    coeffMemW (coeffMemW (coeffIdentity computableGt_20 (computableGtC 1)) (coeffIdentity computableGt_20 (computableGtC 2))) (computableGtPow (coeffIdentity (coeffMemW computableGt_8 computableGt_20) (computableGtC 1)) 2)
  unfold factorialInProof_14
  exact coeffIdentity (coeffMemW (primrecFactorial.to_comp.comp computableGt_20) (computableGtPow_13 hbase hN1)) hN1

private theorem computableGt_198 : Computable fun p : ℕ × ℕ => arithmeticInProof_33 p.1 p.2 := by
  unfold arithmeticInProof_33
  exact coeffMemW (coeffIdentity computableGtFactorial_9 (computableGtC 1)) (coeffMemW (computableGtC 64) (computableGtPow computableGtAdd_16 8))

private theorem computableGt_112 : Computable fun p : ℕ × ℕ => arithmeticAbelianHeights_9 p.1 p.2 := by
  unfold arithmeticAbelianHeights_9
  exact coeffMemW (computableGtC 64) (computableGtPow computableGtAdd_16 8)

private theorem computableGt_173 : Computable fun p : ℕ × ℕ => arithmeticVariants_9 p.1 p.2 := by
  unfold arithmeticVariants_9
  exact computableGtPow computableGtAdd_16 24

private theorem computableGtFactorial_26 : Computable fun p : ℕ × ℕ => factorialInProof_8 p.1 p.2 := by
  unfold factorialInProof_8
  exact computableGtPow computableGtAdd_16 24

private theorem computableGt_229 : Computable fun p : ℕ × ℕ => arithmeticInProof_26 p.1 p.2 := by
  unfold arithmeticInProof_26
  exact coeffIdentity computableGt_173 computableGtFactorial_26

private theorem computableGtFactorial_25 : Computable fun p : ℕ × ℕ => factorialInProof_76 p.1 p.2 := by
  unfold factorialInProof_76
  exact computableGtPow computableGtAdd_16 16

private theorem computableGtRange_16 {cm isAdicCompleteIdeal cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => isAdicCompleteIdeal p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => rangeInProof_3 cm isAdicCompleteIdeal cd cp B p.1 p.2 := by
  have hk := computableGt_230
  unfold rangeInProof_3
  exact coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) hk) (coeffIdentity hm (computableGtC 1))) (coeffIdentity hq (computableGtC 1)))
    (coeffIdentity (coeffIdentity hd hp) (computableGtC 1))) (coeffIdentity (hB.comp hk) (computableGtC 1))

theorem computableGt_39 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => allDegreesFormRange B p.1 p.2 := by
  unfold allDegreesFormRange
  exact computableGtRange_16 computableGt_198 computableGt_112 computableGt_229
    computableGtFactorial_25 hB

theorem computableGtFactorial_27 {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * allDegreesFormRange B p.1 p.2 * (allDegreesFormRange B p.1 p.2).factorial := by
  have hc := computableGt_39 hB
  exact coeffMemW (coeffMemW (computableGtC 9) hc) (primrecFactorial.to_comp.comp hc)

private theorem computableGtRange_2 {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (coeffIdentity Computable.id (computableGtC 1)) (computableGtC 0)
      (coeffIdentity (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computableRange_2 {B : ℕ → ℕ} (hB : Computable B) :
    Computable (rangeInProof_9 (allDegreesFormRange B)) := by
  have hc := computableGt_39 hB
  have hg : Computable₂ fun δ N : ℕ => allDegreesFormRange B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (coeffMemW (computableGtC 28) (computableGtPow Computable.fst 9)) Computable.snd)).to₂
  unfold rangeInProof_9
  exact coeffMemW (coeffMemW (computableGtC 4) (computableGtPow (coeffIdentity Computable.id (computableGtC 2)) 216)) (coeffIdentity (computableGtRange_2 hg) (computableGtC 1))

end Arithmetic.AllDegreesForm
