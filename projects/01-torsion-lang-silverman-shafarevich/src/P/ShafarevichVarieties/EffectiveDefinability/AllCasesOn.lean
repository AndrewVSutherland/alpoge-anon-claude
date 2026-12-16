import P.ShafarevichVarieties.EffectiveDefinability.IsSaturated
import P.ShafarevichVarieties.EffectiveDefinability.IsSaturatedComapDistinct
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.CasesOnNatDegreeAddCTheory
open NatPairUnpairPairTheory
section
variable {Γ : List subInProof_46} {a b c d : subInProof_46}
def T (Γ : List subInProof_46) (s : subInProof_46) := {t : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M Γ → M.T s // matrixInProof_24 Γ s t}
def F (Γ : List subInProof_46) := {φ : ∀ M : AlgebraicNumbersMatrixIntermediate, padicAlgCl M Γ → Prop // MatrixPderivGtNotAndCases Γ φ}
def valueEqZero_36 : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def valuationEqOne_9 : T (b :: a :: Γ) a := ⟨_, .tendstoGtCoeff b (.hd Γ a)⟩
def matrixGt_12 : T (c :: b :: a :: Γ) a := ⟨_, .tendstoGtCoeff c (.tendstoGtCoeff b (.hd Γ a))⟩
def addBound_2 (a : subInProof_46) (x : AnalyticOnNhdBallMapsToKroneckerData a) : T Γ a := ⟨_, .addBound_2 Γ a x⟩
def matrixInProof_44 (a b c : subInProof_46) (f : AnalyticOnNhdBallMapsToKroneckerData a → AnalyticOnNhdBallMapsToKroneckerData b → AnalyticOnNhdBallMapsToKroneckerData c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.negDotProduct (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.depGt (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : subInProof_46) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := matrixInProof_44 .k .k .k (· + ·)
def matrixIdentity_5 : T Γ .k → T Γ .k → T Γ .k := matrixInProof_44 .k .k .k (· * ·)
def valuationSubringInProof_2 (t : T Γ .k) : T Γ .k := matrixInProof_44 .k .k .k (fun x _ => -x) t t
def lieLeNorm (t : T Γ .k) : T Γ .k := matrixInProof_44 .k .k .k (fun x _ => x⁻¹) t t
def evalEqZero_11 : T Γ .k := addBound_2 .k (0 : ℂ)
def z1Impl : T Γ .k := addBound_2 .k (1 : ℂ)
def algebraMapNeZero : T Γ .n := addBound_2 .n (0 : ℕ)
def aevalEqPolynomial_2 (t : T Γ .n) : T Γ .n := matrixInProof_44 .n .n .n (fun a _ : ℕ => a + 1) t t
def coeffEqSupport (t : T Γ .n) : T Γ .k := matrixInProof_44 .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def padicIntIffValuation : T Γ .e → T Γ .n → T Γ .k := matrixInProof_44 .e .n .k fun e i => e i
def distBound_5 : T Γ .k → T Γ .e → T Γ .e := matrixInProof_44 .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def matrixAll : T Γ .e → T Γ .k → T Γ .e := matrixInProof_44 .e .k .e fun (e : E) (x : ℂ) => isSaturatedComapDistinct e x
end
def allMatrixGt : F [] := all .k (all .k (all .k ((eq (ad (ad matrixGt_12 valuationEqOne_9) valueEqZero_36) (ad matrixGt_12 (ad valuationEqOne_9 valueEqZero_36))).depGt ((eq (ad evalEqZero_11 valueEqZero_36) valueEqZero_36).depGt ((eq (ad (valuationSubringInProof_2 valueEqZero_36) valueEqZero_36) evalEqZero_11).depGt
  ((eq (matrixIdentity_5 (matrixIdentity_5 matrixGt_12 valuationEqOne_9) valueEqZero_36) (matrixIdentity_5 matrixGt_12 (matrixIdentity_5 valuationEqOne_9 valueEqZero_36))).depGt ((eq (matrixIdentity_5 valuationEqOne_9 valueEqZero_36) (matrixIdentity_5 valueEqZero_36 valuationEqOne_9)).depGt ((eq (matrixIdentity_5 z1Impl valueEqZero_36) valueEqZero_36).depGt (((eq valueEqZero_36 evalEqZero_11).negDotProduct.depGt (eq (matrixIdentity_5 valueEqZero_36 (lieLeNorm valueEqZero_36)) z1Impl).negDotProduct).negDotProduct.depGt
    ((eq (lieLeNorm evalEqZero_11) evalEqZero_11).depGt ((eq (matrixIdentity_5 matrixGt_12 (ad valuationEqOne_9 valueEqZero_36)) (ad (matrixIdentity_5 matrixGt_12 valuationEqOne_9) (matrixIdentity_5 matrixGt_12 valueEqZero_36))).depGt (eq evalEqZero_11 z1Impl).negDotProduct)))))))))))
def allDepGt : F [] := all .k (all .e (all .n ((eq (coeffEqSupport algebraMapNeZero) evalEqZero_11).depGt (((eq (coeffEqSupport (aevalEqPolynomial_2 valueEqZero_36)) (ad (coeffEqSupport valueEqZero_36) z1Impl)).depGt (eq (coeffEqSupport (aevalEqPolynomial_2 valueEqZero_36)) evalEqZero_11).negDotProduct).depGt
  ((eq (padicIntIffValuation (distBound_5 matrixGt_12 valuationEqOne_9) algebraMapNeZero) matrixGt_12).depGt ((eq (padicIntIffValuation (distBound_5 matrixGt_12 valuationEqOne_9) (aevalEqPolynomial_2 valueEqZero_36)) (padicIntIffValuation valuationEqOne_9 valueEqZero_36)).depGt ((eq (padicIntIffValuation (matrixAll valuationEqOne_9 matrixGt_12) algebraMapNeZero) z1Impl).depGt
    ((eq (padicIntIffValuation (matrixAll valuationEqOne_9 matrixGt_12) (aevalEqPolynomial_2 valueEqZero_36)) (ad (matrixIdentity_5 (padicIntIffValuation (matrixAll valuationEqOne_9 matrixGt_12) valueEqZero_36) matrixGt_12) (padicIntIffValuation valuationEqOne_9 valueEqZero_36))).depGt (all .k (eq (padicIntIffValuation (matrixAll matrixGt_12 valueEqZero_36) (aevalEqPolynomial_2 valuationEqOne_9)) evalEqZero_11).negDotProduct).negDotProduct))))))))
theorem detIdentity_2 : ContainsSpecialLinearNcardCondition := by
  refine ⟨_, (allMatrixGt.depGt allDepGt).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (pNeNatDegree e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.addBound_2 (a := .k) (0 : ℂ)
  let e₀ := M.addBound_2 (a := .e) (0 : E)
  have injectiveIdentity : ∀ a, dNotMemAdjoin M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (dNotMemAdjoin M a) (dNotMemAdjoin M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, polynomialMvPolynomial_3 M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (dNotMemAdjoin M 0)).2.2.1
      | succ i =>
        rw [polynomialMvPolynomial_3, injectiveIdentity]
        exact Eq.trans (h2 (v 0) e (dNotMemAdjoin M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.addBound_2 (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, nontrivialTensorProduct fun v n => ?_, charZeroFractionRing (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (dNotMemAdjoin M n) (dNotMemAdjoin M n))
    (h2 o e₀ (dNotMemAdjoin M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (dNotMemAdjoin M n)).2.2.2.2.2.2
    have : ∀ n, isSaturatedComapDistinct (polynomialMvPolynomial_3 M e) x n = polynomialMvPolynomial_3 M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => isSaturatedComapDistinct e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (dNotMemAdjoin M 0)).2.2.2.2.1
      | succ n ih =>
        rw [isSaturatedComapDistinct, ih, polynomialMvPolynomial_3.eq_1 M _ (n + 1), injectiveIdentity]
        exact Eq.symm (h2 x e (dNotMemAdjoin M n)).2.2.2.2.2.1
    refine ⟨polynomialMvPolynomial_3 M e, x, he, ?_⟩
    rw [this, polynomialMvPolynomial_3, injectiveIdentity]
    exact hx
  · simp only [injectiveIdentity]
    exact (h2 o e₀ (dNotMemAdjoin M n)).2.1
end EffectiveDefinability.CasesOnNatDegreeAddCTheory
