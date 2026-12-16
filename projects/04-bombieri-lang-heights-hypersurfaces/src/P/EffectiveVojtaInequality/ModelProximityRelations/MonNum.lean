module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.WittVector2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations.RelationsRenameRenameTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.IntegerPointTransfer Arithmetic.V.DegreeOneTransfer
  Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory

def mvPolynomialInProof_153 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    Pt p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (idealMvPowerSeries K fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K (l, q.2))
    (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)

def inlInProof_7 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → ArithmeticCarrier_2 α β μ × Fin d :=
  fun l => (.inl l, i)

theorem injectiveInl {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (inlInProof_7 (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem grpOverMemSubmodule_12 (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (wittVector_25 K m) (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1))) ∈
      submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  have he : (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (wittVector_25 K m) (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← wittVectorEqCoeff_3]
    exact wittVectorEqGrpOver m (fun l => (l, q.2)) _
  rw [← he]
  exact coeffMemAdd m _ k q hk

theorem grpOverGtInr_2 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
                (rename (fun l => inlInProof_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) ∈
      submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  have h := grpOverMemSubmodule_12 den num e u a E mon m k hk (.inr (.inl false), i)
  simpa only [mvPolynomialInProof_28, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, inlInProof_7] using h

theorem grpOverMemSubmodule_3 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  have h := grpOverMemSubmodule_12 den num e u a E mon m k hk (.inr (.inl true), i)
  simpa only [mvPolynomialInProof_28, map_sub, map_mul, map_pow, map_X, rename_X] using h

theorem grpOverGtInr (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
                  (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  have h := grpOverMemSubmodule_12 den num e u a E mon m k hk (.inr (.inr (b, j)), i)
  simpa only [mvPolynomialInProof_28, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, inlInProof_7] using h

omit [CharP K p] in
theorem toRingHomEqEval (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (pull p K n (inlInProof_7 (μ := μ) i)).toRingHom (rel p K n (den i) (num i) l) =
      mvPolynomialInProof_153 p K n den num e u a E mon (.inl l, i) := by
  simp only [rel, mvPolynomialInProof_153, mvPolynomialWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    wittVectorEqEval, wittVectorEqAevalIdentity_3, mvPolynomialInProof_28, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X,
    Function.comp_def, inlInProof_7]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem submoduleRel (n k : ℕ) (overInProof_24 : InjectiveSubmoduleDepCondition p K n) (i : Fin d) :
    (submoduleInProof_15 p K n k (rel p K n (den i) (num i))).map (pull p K n (inlInProof_7 (μ := μ) i)).toLinearMap ≤
      submoduleInProof_15 p K n k (mvPolynomialInProof_153 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (overInProof_24 (inlInProof_7 i) (injectiveInl i)).2.2.2.2 (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i))
    _ _ k (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l j _ => by
      rw [toRingHomEqEval den num e u a E mon n i l]

omit [CharP K p] in
theorem pullInl_2 (n : ℕ) (overInProof_24 : InjectiveSubmoduleDepCondition p K n) (i : Fin d) {γ : Type} (g : γ → α ⊕ β)
    (P : MvPolynomial γ K) :
    pull p K n (inlInProof_7 (μ := μ) i) (grpOver p _ K (rename g P)) =
      grpOver p _ K (rename (fun x => inlInProof_7 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(overInProof_24 (inlInProof_7 i) (injectiveInl i)).2.2.2.1, rename_rename]
  rfl
end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem grpOverEqAeval (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOverEqSuccPos, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (depEqCoeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem evalIdentity_54 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittVector_25 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← wittVectorEqCoeff_3, h, eval₂_comp_left, eval_map]
  rfl

theorem hEqCoeff {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonImpl : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonImpl h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

end Arithmetic.V.EffectiveForm.ModelProximityRelations.RelationsRenameRenameTheory
