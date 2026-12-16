import P.ShafarevichVarieties.EffectiveDefinability.AndNot
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability
open MvPolynomial
def ilImpl {α : Type} (e e' : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then e (n / 2) else e' (n / 2)
inductive subringInProof_4 : Type
  | add | mul | one
  | not (φ : subringInProof_4) | and (φ ψ : subringInProof_4) | ex (φ : subringInProof_4) | all (φ : subringInProof_4)
  | supportEqAlgebraMap (f : ℕ → ℕ) (r : ℕ → ℕ → ℕ) (hf : Primrec f) (hr : Primrec₂ r) (φ : subringInProof_4)
def subringInProof_4.IsSaturatedImpl (K : Type) [Field K] : subringInProof_4 → ℕ → (ℕ → K) → Prop
  | .add, _, e => e 0 + e 1 = e 2
  | .mul, _, e => e 0 * e 1 = e 2
  | .one, _, e => e 0 = 1
  | .not φ, n, e => ¬ φ.IsSaturatedImpl K n e
  | .and φ ψ, n, e => φ.IsSaturatedImpl K n e ∧ ψ.IsSaturatedImpl K n e
  | .ex φ, n, e => ∃ e', φ.IsSaturatedImpl K n (ilImpl e e')
  | .all φ, n, e => ∀ i < n.unpair.2, φ.IsSaturatedImpl K (Nat.pair n.unpair.1 i) e
  | .supportEqAlgebraMap f r _ _ φ, n, e => φ.IsSaturatedImpl K (f n) fun i => e (r n i)
abbrev E := ℕ → ℂ
def ValuationCondition {α : Type} (enc : α → ℕ) (P : α → E → Prop) : Prop := ∃ φ : subringInProof_4, ∀ a e, P a e ↔ φ.IsSaturatedImpl ℂ (enc a) e
def MvPolynomialIsAlgClosedCondition : Prop := ∀ (φ : subringInProof_4) (n : ℕ), ∃ T : Finset (Finset (MvPolynomial ℕ ℤ) × MvPolynomial ℕ ℤ), ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K),
  φ.IsSaturatedImpl K n e ↔ ∃ t ∈ T, (∀ p ∈ t.1, aeval e p = 0) ∧ aeval e t.2 ≠ 0
def UltrafilterFilterCondition : Prop := ∀ (φ : subringInProof_4) (n : ℕ → ℕ) (c : E), (∀ e, ∃ w, φ.IsSaturatedImpl ℂ (n w) (ilImpl c e)) → ∃ W, ∀ e, ∃ w ≤ W, φ.IsSaturatedImpl ℂ (n w) (ilImpl c e)
def ValuationConditionPairCondition : Prop := ∀ P : ℕ × ℕ → E → Prop, ValuationCondition (fun a => Nat.pair a.1 a.2) P → (∀ k e, ∃ w, P (k, w) e) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k e, ∃ w ≤ G k, P (k, w) e
inductive subInProof_46 | n | k | e
abbrev AnalyticOnNhdBallMapsToKroneckerData : subInProof_46 → Type
  | .n => ℕ
  | .k => ℂ
  | .e => E
abbrev AlgebraicNumbersMatrixIntermediate := NatPairUnpairPairTheory.AddBoundPderivGtSubmoduleAndData AnalyticOnNhdBallMapsToKroneckerData
def dNotMemAdjoin (M : AlgebraicNumbersMatrixIntermediate) (a : ℕ) : M.T .n := M.ackBound (n := .n) (0 : ℕ) (fun a _ : ℕ => a + 1) a
def polynomialMvPolynomial_3 (M : AlgebraicNumbersMatrixIntermediate) (e : M.T .e) (i : ℕ) : M.T .k := M.ap (a := .e) (b := .n) (c := .k) (fun e i => e i) e (dNotMemAdjoin M i)
def SignIdentityWittVectorCondition (M : AlgebraicNumbersMatrixIntermediate) (F : Field (M.T .k)) : Prop := (∀ x y, F.add x y = M.ap (a := .k) (b := .k) (c := .k) (· + ·) x y) ∧
  (∀ x y, F.mul x y = M.ap (a := .k) (b := .k) (c := .k) (· * ·) x y) ∧ F.one = M.addBound_2 (a := .k) (1 : ℂ)
def PrimrecSubringCondition : Prop := (∀ f : ℕ → ℕ → ℕ, Primrec₂ f → NatPairUnpairPairTheory.subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ a b, M.ap (a := .n) (b := .n) (c := .n) f (dNotMemAdjoin M a) (dNotMemAdjoin M b) = dNotMemAdjoin M (f a b)) ∧
  NatPairUnpairPairTheory.subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ x a, M.pderivGt (a := .n) (b := .n) (· < ·) x (dNotMemAdjoin M a) ↔ ∃ i < a, x = dNotMemAdjoin M i
def ContainsSpecialLinearNcardCondition : Prop := NatPairUnpairPairTheory.subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => (∃ F : Field (M.T .k), SignIdentityWittVectorCondition M F ∧ @IsAlgClosed _ F ∧ @CharZero _ F.toDivisionRing.toRing.toAddGroupWithOne.toAddMonoidWithOne) ∧
  ∀ (v : ℕ → M.T .k) (m : ℕ), ∃ e, ∀ i < m, polynomialMvPolynomial_3 M e i = v i
def SubringPderivGtCondition : Prop := ∀ φ : subringInProof_4, NatPairUnpairPairTheory.subringInProof_10 fun M : AlgebraicNumbersMatrixIntermediate => ∀ F : Field (M.T .k), SignIdentityWittVectorCondition M F → ∀ a e,
  M.pderivGt (a := .n) (b := .e) (φ.IsSaturatedImpl ℂ) (dNotMemAdjoin M a) e ↔ @subringInProof_4.IsSaturatedImpl _ F φ a (polynomialMvPolynomial_3 M e)
def EncCondition : Prop := PrimrecSubringCondition → ContainsSpecialLinearNcardCondition → SubringPderivGtCondition
def EncCondition_2 : Prop := NatPairUnpairPairTheory.SubringPderivGtCondition_2 → MvPolynomialIsAlgClosedCondition → UltrafilterFilterCondition → PrimrecSubringCondition → ContainsSpecialLinearNcardCondition → SubringPderivGtCondition → ValuationConditionPairCondition
end EffectiveDefinability
