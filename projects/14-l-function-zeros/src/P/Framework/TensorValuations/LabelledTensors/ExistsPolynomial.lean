module

public import P.Framework.TensorValuations.LabelledTensors.SumLeLog
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes
import P.Framework.TensorValuations.LabelledTensors.AsIdealEqP

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def logInProof_108 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (polynomialInProof_19 A t x).coeff k

private theorem logEqCoeff (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    logInProof_108 A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [logInProof_108, polynomialInProof_19, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem polynomialBound_41 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (labelledTensor (logInProof_108 A k t) y) ≤ F.val (labelledTensor t y) + F.g y * Real.log (N + 1) := by
  have differentiableOnEqExp : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.valueNonneg_17 y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.const _ y isEmptyElim, F.const t y isEmptyElim, zero_add]
    exact differentiableOnEqExp
  by_cases h0 : logInProof_108 A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.valueNonneg_3 _) differentiableOnEqExp
  have he : logInProof_108 A k t =
      ∑ ρ : Fin (N + 1), (ProdIteEqNatDegreeProdLeTheory.zeroLocusNeEval ρ).coeff k • fun x => (polynomialInProof_19 A t x).eval (ProdIteEqNatDegreeProdLeTheory.existsIdealMvPolynomial ρ) := by
    funext x
    rw [Finset.sum_apply, logInProof_108, ProdIteEqNatDegreeProdLeTheory.coeffIdentity_36 (polynomialInProof_19 A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.infinitePlaceLeLogHeight _ y (s := F.val (labelledTensor t y)) (fun ρ _ => F.finrankBound ((IsRationalTensorRestriction.smul _ _).trans
    ⟨_, fun x => ProdIteEqNatDegreeProdLeTheory.evalIdentity_109 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (hG0Impl : 0 < G)
include hG hG0Impl

private theorem ExpPolynomialCondition.logInProof_108 (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : ExpPolynomialCondition F ℓ G y T r) :
    ExpPolynomialCondition F ℓ G y (logInProof_108 A k T) (r + G * Real.log (N + 1)) := by
  simpa using ExpPolynomialCondition.map hG0Impl (ArithmeticProofFramework.FlatRealization.logInProof_108 A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [logEqCoeff, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.padicNormSumLe _ (logEqCoeff A k s))
    (fun t => (polynomialBound_41 A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem ExpPolynomialCondition.rBound_12 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CastRingHomCondition A e S T)
    (h0 : S ≠ 0) (h : ExpPolynomialCondition F ℓ G y T r) : isAlgClosedIsLocalRing F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine aLeB_8 (C := G) (n := D) fun m _ => ExpPolynomialCondition.mulLeR hG0Impl ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : ArithmeticProofFramework.FlatRealization.logInProof_108 B (e * m) (tensorPower m T) = tensorPower m S := by
    funext x
    obtain ⟨q, hq, hq0Impl⟩ := polynomialIff_2.1 (hA.finrankEqSubmodule m) x
    rw [ArithmeticProofFramework.FlatRealization.logInProof_108, hq, Polynomial.coeff_X_pow_mul']
    simp [hq0Impl]
  rw [← hS]
  refine ExpPolynomialCondition.logInProof_108 hG hG0Impl B (e * m) (fun a b => ?_) (h.finrankEqSubmodule hG0Impl m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG hG0Impl in
theorem CastRingHomCondition.existsPolynomial_3 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : CastRingHomCondition A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, CastRingHomCondition B e (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, polynomialIff_2.2 fun x => ?_⟩
  obtain ⟨q, hq, hq0Impl⟩ := polynomialIff_2.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, hq0Impl]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [polynomialInProof_19, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [tensorKroneckerProduct, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, hvImpl⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvImpl]), zero_mul]

end ArithmeticProofFramework.FlatRealization
