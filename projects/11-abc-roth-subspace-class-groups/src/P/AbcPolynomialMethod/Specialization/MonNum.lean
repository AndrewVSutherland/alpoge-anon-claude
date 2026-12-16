import P.AbcPolynomialMethod.Specialization.AddSubCancel
import P.AbcPolynomialMethod.Specialization.Specialize
import P.AbcPolynomialMethod.Specialization.WittVector
import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum
import P.AbcPolynomialMethod.Specialization.ClsPadicValRat

noncomputable section
namespace ExplicitBounds.EffectiveFormSteps.RelationsRenameRenameTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition (ExplicitBoundsCarrier_6 mvPolynomialInProof_28 wittVector_71 wittVectorEqCoeff_31 wittVectorEqGrpOver_2)

def mvPolynomialInProof_153 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    Pt p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (idealMvPowerSeries K fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => aevalIdentity p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => n) K (l, q.2))
    (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1)

def inlInProof_7 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → ExplicitBoundsCarrier_6 α β μ × Fin d :=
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
    grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (wittVector_71 K m) (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1))) ∈
      Arithmetic.submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  have he : (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (wittVector_71 K m) (mvPolynomialInProof_28 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← wittVectorEqCoeff_31]
    exact wittVectorEqGrpOver_2 m (fun l => (l, q.2)) _
  rw [← he]
  exact CosSinDistCondition.coeffMemAdd m _ k q hk

theorem grpOverGtInr_2 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K
                (rename (fun l => inlInProof_7 (μ := μ) i (Sum.inl l)) (map (wittVector_71 K m) (den i))) ∈
      Arithmetic.submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  simpa only [mvPolynomialInProof_28, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, inlInProof_7] using
    grpOverMemSubmodule_12 den num e u a E mon m k hk (.inr (.inl false), i)

theorem grpOverMemSubmodule_3 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      Arithmetic.submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  simpa only [mvPolynomialInProof_28, map_sub, map_mul, map_pow, map_X, rename_X] using
    grpOverMemSubmodule_12 den num e u a E mon m k hk (.inr (.inl true), i)

theorem grpOverGtInr (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K
                  (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                grpOver p (fun _ : ExplicitBoundsCarrier_6 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      Arithmetic.submoduleInProof_15 p K (m + 1) k (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) := by
  simpa only [mvPolynomialInProof_28, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, inlInProof_7] using
    grpOverMemSubmodule_12 den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem wittVectorEqAevalIdentity_11 {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (SharpInequalityReduction.preimageImpl p K n e).toRingHom (aevalIdentity p (fun _ : σ => n) K s) =
      aevalIdentity p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [aevalIdentity, SharpInequalityReduction.preimageImpl, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [aevalIdentity, h]

omit [CharP K p] in
private theorem wittVectorEqEval_6 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (SharpInequalityReduction.preimageImpl p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact wittVectorEqAevalIdentity_11 n e (y l)

omit [CharP K p] in
theorem toRingHomEqEval (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (SharpInequalityReduction.preimageImpl p K n (inlInProof_7 (μ := μ) i)).toRingHom
        (SharpInequalityReduction.aevalIdentityInl_5 p K n (den i) (num i) l) =
      mvPolynomialInProof_153 p K n den num e u a E mon (.inl l, i) := by
  simp only [SharpInequalityReduction.aevalIdentityInl_5, mvPolynomialInProof_153, SharpInequalityReduction.mvPolynomialWittVector, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, wittVectorEqEval_6, wittVectorEqAevalIdentity_11, mvPolynomialInProof_28, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, inlInProof_7]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem submoduleRel (n k : ℕ) (overInProof_24 : SharpInequalityReduction.InjectiveSubmoduleDepCondition_2 p K n) (i : Fin d) :
    (Arithmetic.submoduleInProof_15 p K n k (SharpInequalityReduction.aevalIdentityInl_5 p K n (den i) (num i))).map
        (SharpInequalityReduction.preimageImpl p K n (inlInProof_7 (μ := μ) i)).toLinearMap ≤
      Arithmetic.submoduleInProof_15 p K n k (mvPolynomialInProof_153 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (overInProof_24 (inlInProof_7 i) (injectiveInl i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [toRingHomEqEval den num e u a E mon n i l]

omit [CharP K p] in
theorem pullInl_2 (n : ℕ) (overInProof_24 : SharpInequalityReduction.InjectiveSubmoduleDepCondition_2 p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    SharpInequalityReduction.preimageImpl p K n (inlInProof_7 (μ := μ) i) (grpOver p _ K (rename g P)) =
      grpOver p _ K (rename (fun x => inlInProof_7 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(overInProof_24 (inlInProof_7 i) (injectiveInl i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem grpOverEqAeval (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : grpOver p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [grpOver, aeval_X]
      simp only [aevalIdentity, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem evalIdentity_54 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittVector_71 K m) P) := by
  rw [← wittVectorEqCoeff_31, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem hEqCoeff {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonImpl : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonImpl h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end ExplicitBounds.EffectiveFormSteps.RelationsRenameRenameTheory
