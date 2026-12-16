module

public import P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
import P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
variable {A B : Type}

structure ImpCongrRightData (e : mvPolynomialMatrix A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace ImpCongrRightData
variable {e e' : mvPolynomialMatrix A} {f : mvPolynomialMatrix B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem algebraMapIdentity_3 (h : ImpCongrRightData e φ) : FlatRecTheory.ImpCongrRightData e φ := ⟨h.one, h.zero, h.wt⟩

theorem xIdentity_48 (h : ImpCongrRightData e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem evalDistinct (h : ImpCongrRightData e φ) (h' : ImpCongrRightData e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.finsuppStrictBound ≤ e'.finsuppStrictBound)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.ZXCondition e' :=
  FlatRecTheory.zXCondition_3 h.algebraMapIdentity_3 h'.algebraMapIdentity_3 hd hφ hw

theorem comapSubmodule (h : ImpCongrRightData e φ) (g : B → A) : ImpCongrRightData (e.comapSubmodule g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : ImpCongrRightData e φ) (h' : ImpCongrRightData f ψ) :
    ImpCongrRightData (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.algebraMapIdentity_3.mul h'.algebraMapIdentity_3
  ⟨H.one, H.zero, H.wt⟩

theorem labGtRec [Fintype A] (h : ImpCongrRightData e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (lab : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    ImpCongrRightData (e.labGtRec M lab q) fun ω => Sum.rec (φ ω) fun p => lab p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = lab p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end ImpCongrRightData

theorem recGt_2 (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    ImpCongrRightData (cMFieldProperties_3 I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) :=
  let H := FlatRecTheory.recGt_2 I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem recGt_5 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    ImpCongrRightData (hend n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def ReadCondition [Fintype A] (e e' : mvPolynomialMatrix A) : Prop := e.LabConvexHullCondition e' ∧ e'.LabConvexHullCondition e

theorem ReadCondition.up [Fintype A] {e e' : mvPolynomialMatrix A} (h : ReadCondition e e') (c : ℝ) :
    ReadCondition (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem ReadCondition.mul [Fintype A] [Fintype B] {e e' : mvPolynomialMatrix A} {f f' : mvPolynomialMatrix B} (h : ReadCondition e e')
    (h' : ReadCondition f f') : ReadCondition (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem adjoinIdentityIdentity_4 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → mvPolynomialMatrix A} {a a' : ι → mvPolynomialMatrix A} (hb : ∀ k, ReadCondition (b k) (b' k))
    (ha : ∀ i, ReadCondition (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s b a m).ex F G = (adjoinIdentity s b' a' m).ex F G :=
  le_antisymm (expIdentityMulLeMulOfNonnegLeftLe F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (expIdentityMulLeMulOfNonnegLeftLe F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
