module

public import P.Framework.TensorValuations.LabelledTensors.OfIsomorphic
public import P.Framework.TensorValuations.LabelledTensors.ZeroLocusNeEval

@[expose] public section

open Finset Polynomial

namespace ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

noncomputable def hcoeffInProof (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def asIdealEqP (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem natDegreeBound_19 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (hcoeffInProof A T x).natDegree ≤ asIdealEqP A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans <|
    (natDegree_prod_le _ _).trans <| sum_le_sum fun v _ => ?_
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem evalIdentity_109 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (hcoeffInProof A T x).eval t = applyTensorMaps (fun v a b => (A v a b).eval t) T x := by
  simp [hcoeffInProof, applyTensorMaps, eval_finsetSum, eval_prod]

theorem coeffIdentity_137 {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose q hq using fun i => X_pow_dvd_iff.mpr (hp i)
  rw [prod_congr rfl fun i _ => hq i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  exact prod_congr rfl fun i _ => by rw [hq i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

omit [∀ v, Fintype (X v)] in
theorem mulIdentity_307 (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyTensorMaps (fun v a b => (if v = o then c else 1) * B v a b) T x = c * applyTensorMaps B T x := by
  simp only [applyTensorMaps, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

theorem evalGt_10 {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : PolynomialCoeffCondition A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    tensorPower n S x = ∑ j : Fin (asIdealEqP A * n + 1), (zeroLocusNeEval j).coeff (e * n) *
      applyTensorMaps (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (existsIdealMvPolynomial j))
        (tensorPower n T) x := by
  set P : ℚ[X] := ∏ i, hcoeffInProof A T fun v => x v i with hP
  have hdegImpl : P.natDegree < asIdealEqP A * n + 1 := Nat.lt_succ_of_le <| (natDegree_prod_le _ _).trans <|
    (sum_le_sum fun i _ => natDegreeBound_19 A T _).trans (by simp [mul_comm])
  have hc : P.coeff (e * n) = tensorPower n S x := by
    rw [hP, coeffIdentity_137]
    · exact prod_congr rfl fun i _ => by simpa [hcoeffInProof] using h (fun v => x v i) e le_rfl
    · intro i d hd
      simpa [hcoeffInProof, hd.ne] using h (fun v => x v i) d hd.le
  rw [← hc, coeffIdentity_36 P hdegImpl]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [hP, eval_prod]
  simp only [evalIdentity_109]
  exact congrFun (integralIdentity_8 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (existsIdealMvPolynomial j)) fun _ => T) x

end ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory
