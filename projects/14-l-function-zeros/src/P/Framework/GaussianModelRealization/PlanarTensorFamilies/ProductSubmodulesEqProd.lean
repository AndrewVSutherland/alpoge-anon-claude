module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ScalarColumnImage2
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Pattern

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem mulEqInl_2 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (t' : mvPolynomialMatrix B') (u' : mvPolynomialMatrix A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (integralIdentityIdentity_2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [integralIdentityIdentity_2, mvPolynomialMatrix.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem mulIdentity_289 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (t' : mvPolynomialMatrix B') (u' : mvPolynomialMatrix A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (integralIdentityIdentity_2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (integralIdentityIdentity_2 s t u k).ex F G * (integralIdentityIdentity_2 s t' u' k').ex F G := by
  rw [← kroneckerMapTraceEnd.mulIdentity_46 F]
  refine kroneckerMapTraceEnd.notNotIteTrueEq F G ?_ ?_ <;>
    refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact mulEqInl_2 ..
    | exact Eq.symm (mulEqInl_2 s t u t' u' k k' _)
    | (erw [IteNeRightIffFlatTheory.inlIdentity_4, inlIdentity_5, inlIdentity_5, inlIdentity_5, mvPolynomialMatrix.inlIdentity_4, mvPolynomialMatrix.inlIdentity_4]
       exact add_add_add_comm ..)

theorem expIdentity_49 [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem valueEqZero_690 [IsEmpty A] (t u : mvPolynomialMatrix A) : (evalEqZero s t u).ex F G = 0 :=
  kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun _ => Fintype.sum_empty _)

theorem withLpIdentity (t u : mvPolynomialMatrix A) :
    evalEqZero s t u = (integralIdentityIdentity_2 s t u fun β α => aevalIdentity_3 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem adjoinIdentityEqAevalIdentity {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A)
    (m : Matrix κ ι ℚ) :
    adjoinIdentity s b a m = (integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) fun β α => aevalIdentity_3 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => aevalIdentityIdentity_5 _)

theorem mulIdentity_69 (t u : mvPolynomialMatrix A) (t' u' : mvPolynomialMatrix B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G * (evalEqZero s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [valueEqZero_690 F s G, valueEqZero_690 F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [valueEqZero_690 F s G, valueEqZero_690 F s G t' u', mul_zero]
  have hk : (fun β α : A × B => aevalIdentity_3 (β = α)) = fun β α => aevalIdentity_3 (β.1 = α.1) * aevalIdentity_3 (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg aevalIdentity_3 (propext Prod.ext_iff)).trans (aevalIdentityIdentity_4 _ _)
  rw [withLpIdentity, withLpIdentity, withLpIdentity, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, hk,
    mulIdentity_289 F s G t u t' u' (fun β α => aevalIdentity_3 (β = α)) fun β α => aevalIdentity_3 (β = α), expIdentity_49]
  ring

theorem productSubmodulesEqProd_2 (Y : P → kroneckerMapTraceEnd) : (IteNeRightIffFlatTheory.productSubmodules Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [kroneckerMapTraceEnd.expIdentity_20 F G (IteNeRightIffFlatTheory.productSubmodulesNeZero h), IteNeRightIffFlatTheory.productSubmodulesEqSum_2 F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (kroneckerMapTraceEnd.expIdentity_20 F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (kroneckerMapTraceEnd.valueEqZero_84 F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, mvPolynomialMatrix (ℬ p)) (u : ∀ p, mvPolynomialMatrix (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem productSubmodulesEqInl (z) :
    (integralIdentityIdentity_2 s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [integralIdentityIdentity_2, mvPolynomialMatrix.productSubmodules]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem productSubmodulesEqInl_3 (K) (z) : (integralIdentityIdentity_2 s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u) K).supportLeUniv z =
    ∑ p, ((t p).supportLeUniv (fun l => z (.inl ⟨p, l⟩)) + (u p).supportLeUniv fun l => z (.inr ⟨p, l⟩)) :=
  (inlIdentity_5 ..).trans <|
    (congrArg₂ (· + ·) (mvPolynomialMatrix.productSubmodulesEqSum ..) (mvPolynomialMatrix.productSubmodulesEqSum ..)).trans sum_add_distrib.symm

private theorem productSubmodulesEqInl_2 (z) : (IteNeRightIffFlatTheory.productSubmodules fun p => integralIdentityIdentity_2 s (t p) (u p) (k p)).supportLeUniv z =
    ∑ p, ((t p).supportLeUniv (fun l => z ⟨p, .inl l⟩) + (u p).supportLeUniv fun l => z ⟨p, .inr l⟩) :=
  (IteNeRightIffFlatTheory.productSubmodulesEqSum ..).trans (sum_congr rfl fun _ _ => inlIdentity_5 ..)

theorem productSubmodulesEqProd_3 : (integralIdentityIdentity_2 s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (integralIdentityIdentity_2 s (t p) (u p) (k p)).ex F G := by
  rw [← productSubmodulesEqProd_2]
  refine kroneckerMapTraceEnd.notNotIteTrueEq F G
    (kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact productSubmodulesEqInl ..
    | exact Eq.symm (productSubmodulesEqInl s t u k _)
    | (simp only [productSubmodulesEqInl_3, productSubmodulesEqInl_2] <;> rfl)

theorem expIdentity_56 (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem productSubmodulesEqProd (t u : ∀ p, mvPolynomialMatrix (𝒜 p)) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => aevalIdentity_3 (β = α)) = fun β α => ∏ p, aevalIdentity_3 (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg aevalIdentity_3 (propext funext_iff)).trans (aevalIdentityIdentity_16 _)
    rw [withLpIdentity, kroneckerMapTraceEnd.expIdentity_8, hk, productSubmodulesEqProd_3 F s G t u fun p β α => aevalIdentity_3 (β = α),
      expIdentity_56 s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [withLpIdentity, kroneckerMapTraceEnd.expIdentity_8]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [valueEqZero_690 F s G,
      prod_eq_zero (mem_univ p) (valueEqZero_690 F s G (t p) (u p))]

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
