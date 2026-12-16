module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.GoodReduction

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial FormMvPolynomialHomogeneousFormData

def formHomogeneous_2 : FormMvPolynomialHomogeneousFormData ℚ 2 where
  form := ![X 0 ^ 2 + X 1 ^ 2, X 1 ^ 2]
  homogeneous := by
    intro e
    fin_cases e
    · exact (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
    · exact isHomogeneous_X_pow 1 2
  hXEqZero := by
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext e
    fin_cases e
    · simpa [h1] using h0
    · simpa using h1

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

theorem aevalEqPow_2 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    (fun e => aeval x (f.mvPolynomialInProof_90 i e)) = f.algebraicClosureInProof_5^[i] x := by
  induction i with
  | zero => funext e; simp [mvPolynomialInProof_90]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext e
    simp only [mvPolynomialInProof_90, algebraicClosureInProof_5, aeval_bind₁]

theorem powNeZero_5 (i : ℕ) {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    f.algebraicClosureInProof_5^[i] x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (f.hXEqZero _ fun e => congrFun h e)

theorem mvPolynomialIsHomogeneous_8 (i : ℕ) (e : Fin 2) : (f.mvPolynomialInProof_90 i e).IsHomogeneous (d ^ i) := by
  induction i generalizing e with
  | zero => simpa [mvPolynomialInProof_90] using isHomogeneous_X F e
  | succ i ih =>
    have := (f.homogeneous e).aeval (f.mvPolynomialInProof_90 i) ih
    simpa [mvPolynomialInProof_90, pow_succ, aeval_eq_bind₁] using this

theorem aevalIdentity_70 {A : Type*} [CommRing A] [Algebra F A] (G : MvPolynomial (Fin 2) F) (a : A) :
    Polynomial.aeval a (pNeTotalDegree G) = aeval ![a, 1] G := by
  have h : (fun e => Polynomial.aeval a ((![Polynomial.X, 1] : Fin 2 → Polynomial F) e)) =
      ![a, 1] := by
    ext e; fin_cases e <;> simp
  rw [pNeTotalDegree, ← AlgHom.comp_apply, comp_aeval, h]

theorem evalIdentity_155 (G : MvPolynomial (Fin 2) F) (a : F) : (pNeTotalDegree G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, aevalIdentity_70]
  rfl

theorem mvPolynomialIdentity_5 {K : Type*} [CommRing K] {G : MvPolynomial (Fin 2) K} {m : ℕ}
    (hG : G.IsHomogeneous m) (c : K) (x : Fin 2 → K) : eval (c • x) G = c ^ m * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s 0 + s 1 = m := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← hs', pow_add]
  ring

namespace FormMvPolynomialHomogeneousFormData

theorem valueNeZero_237 {x : Fin 2 → F} (hx : x ≠ 0) : f.apply x ≠ 0 := by
  intro h
  have h0 := f.hXEqZero (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [MvPolynomial.aeval_algebraMap_apply]
    simpa [apply] using congrArg (algebraMap F (AlgebraicClosure F)) (congrFun h e)
  exact hx (funext fun e => (algebraMap F (AlgebraicClosure F)).injective (by
    simpa using congrFun h0 e))

theorem powNeZero_12 {x : Fin 2 → F} (hx : x ≠ 0) (k : ℕ) : f.apply^[k] x ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.valueNeZero_237 ih

theorem powIdentity_187 (c : F) (x : Fin 2 → F) (k : ℕ) :
    f.apply^[k] (c • x) = c ^ d ^ k • f.apply^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext e
    simp only [apply, Pi.smul_apply, smul_eq_mul, mvPolynomialIdentity_5 (f.homogeneous e),
      pow_succ, pow_mul]

end FormMvPolynomialHomogeneousFormData

theorem isCoprimeMvPolynomial (β : F) (i : ℕ) :
    IsCoprime (pNeTotalDegree (f.mvPolynomialInProof_110 β i)) (pNeTotalDegree (f.mvPolynomialInProof_90 i 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (K := AlgebraicClosure F) _ _ _).2 ?_
  intro a
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [aevalIdentity_70] at h0 h1
  have hNeInProof : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  apply powNeZero_5 f i hNeInProof
  rw [← aevalEqPow_2]
  funext e
  fin_cases e
  · simpa [mvPolynomialInProof_110, h1] using h0
  · simpa using h1

end Corollaries
