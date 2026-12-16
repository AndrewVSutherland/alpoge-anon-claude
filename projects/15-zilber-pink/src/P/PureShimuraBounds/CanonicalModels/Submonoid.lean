import P.PureShimuraBounds.CanonicalModels.MonotoneIterateOfIdLeVal
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open PureShimuraBounds.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def mvPolynomialIsHomogeneous_2 (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem aevalIff_30 (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (mvPolynomialIsHomogeneous_2 d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [mvPolynomialIsHomogeneous_2, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem isHomogeneousTotalDegree (d : ℕ) (c : (κ → Fin N) → ℂ) : (mvPolynomialIsHomogeneous_2 d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem pIdentity_34 {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, mvPolynomialIsHomogeneous_2 d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [mvPolynomialIsHomogeneous_2, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (isHomogeneousTotalDegree d _).coeff_eq_zero e]
theorem valuationSubringGtEval {s : Sc} {α : Type} [LstSubgroupCondition ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : valuationSubringInProof ℂ s f i] [CsImpl ℂ s x j]
    [mulIdentity s (Fintype.card κ) k] [mulIdentity s N l] : valuationSubringInProof ℂ s (fun a => eval x (mvPolynomialIsHomogeneous_2 d (f a))) (max (max i j) (max k l) + 5) := by
  have : mulIdentity s (contDiffAtEqFderiv ℂ α) i := ⟨u.c⟩
  exact (inferInstance : valuationSubringInProof ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.continuousAtGt fun a => aevalIff_30 _ _
attribute [local instance] valuationSubringGtEval
theorem countableInProof {β : Type} [LstSubgroupCondition ℂ β] (b : ContainsSpecialLinearImpl R) (c : contDiffAtEqFderiv ℂ β ≤ R) {S : β → Prop} (h : ElimCardValuationSubringCondition R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ MvPolynomialMatrixCondition ℂ (A 3 R) x') ∧ ({x | S x}.Countable → MvPolynomialMatrixCondition ℂ (A 3 R) x) := by
  have u : ∀ R, contDiffAtEqFderiv ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, SubmoduleMatrixCondition ℂ (A 2 R) () x → MvPolynomialMatrixCondition ℂ (A 3 R) x := fun x a =>
    addIdentity_20 1 2 R ▸ OptMemAlgebraicClosureIffTheory.algebraicIndependentAlgebraic_2.1 Unit β _ (le_trans b (rBound_3 2 R)) (u _) (c.trans (rBound_3 2 R)) () x (·.elim) a
  exact (primePadicAlgCl_2.intermediateFieldInProof_10 Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def submonoidInProof_10 (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (mvPolynomialIsHomogeneous_2 δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (mvPolynomialIsHomogeneous_2 (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (mvPolynomialIsHomogeneous_2 (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (mvPolynomialIsHomogeneous_2 ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (mvPolynomialIsHomogeneous_2 (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (mvPolynomialIsHomogeneous_2 δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem submonoidInProof_10.algebraicIndependentEqZero {p} (s : submonoidInProof_10 δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : submonoidInProof_10 δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (isHomogeneousTotalDegree _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (isHomogeneousTotalDegree (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((isHomogeneousTotalDegree (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      mvPolynomialIsHomogeneous_2 ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * mvPolynomialIsHomogeneous_2 (δ + h) (p.2.1 t) ^ (i : ℕ) * mvPolynomialIsHomogeneous_2 δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((isHomogeneousTotalDegree _ _).mul ((isHomogeneousTotalDegree _ _).pow _)).mul ((isHomogeneousTotalDegree _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem submonoidInProof_10.elimBound {p} (s : submonoidInProof_10 δ h l x p) (b : ContainsSpecialLinearImpl R) (l1 : Fintype.card κ ≤ R) (l2Impl : N ≤ R) (expLeNorm : r ≤ R) (a : ∀ y, MvPolynomialMatrixCondition ℂ R (x y)) :
    ∃ p, submonoidInProof_10 δ h l x p ∧ MvPolynomialMatrixCondition ℂ (A 63 R) p := by
  have := primePadicAlgCl_2.intermediateFieldInProof_11.sAImpl b
  have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨l1⟩
  have : mulIdentity (sAImpl b) N 0 := ⟨l2Impl⟩
  have : mulIdentity (sAImpl b) r 0 := ⟨expLeNorm⟩
  have : ∀ t, mulIdentity (sAImpl b) (n t) 0 := fun t => ⟨(l t).trans l2Impl⟩
  have : ∀ y, CsImpl ℂ (sAImpl b) (x y) 0 := fun y => ⟨a y⟩
  exact addIdentity_20 3 60 R ▸ (countableInProof ((sAImpl b).factorialBoundIdentity 60) (subgroupEquivEval (sAImpl b) _ 60) (by unfold submonoidInProof_10; exact aMembership_2 (sAImpl b) 60) s).1
theorem pNeNatDegree {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : ContainsSpecialLinearImpl R) (l1 : Fintype.card κ ≤ R) (l2Impl : N ≤ R)
    (expLeNorm : n ≤ R) (a : MvPolynomialMatrixCondition ℂ R c) (a' : MvPolynomialMatrixCondition ℂ R x) (z : τ ^ n + ∑ i, eval x (mvPolynomialIsHomogeneous_2 (e i) (c i)) * τ ^ (i : ℕ) = 0) : IsAlgebraicSubringCondition (A 27 R) τ := by
  have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨l1⟩
  have : mulIdentity (sAImpl b) N 0 := ⟨l2Impl⟩
  have : mulIdentity (sAImpl b) n 0 := ⟨expLeNorm⟩
  have : CsImpl ℂ (sAImpl b) c 0 := ⟨a⟩
  have : CsImpl ℂ (sAImpl b) x 0 := ⟨a'⟩
  refine addIdentity_20 3 24 R ▸ (countableInProof (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (mvPolynomialIsHomogeneous_2 (e i) (c i)) * τ ^ (i : ℕ) = 0) ((sAImpl b).factorialBoundIdentity 24) (subgroupEquivEval (sAImpl b) _ 24)
    (aMembership_2 (sAImpl b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (mvPolynomialIsHomogeneous_2 (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end PureShimuraBounds.CanonicalModels.BiUnionNeUnivOfTopNotMemFinsetSumTheory
