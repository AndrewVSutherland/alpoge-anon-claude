import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.ShafarevichVarieties.EffectiveDefinability.UnpairPrimrec

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace EffectiveDefinability.SumExtProdExtTheory
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.subalgebraInProof_5.subalgebraEnd_2

structure K : Prop where
  mor : SigmaCondition
  natInProof : SubalgebraCondition_3
  mulEqPow_2 : SubalgebraEndCondition_2
  num : PrimrecPrimrecRelCondition_2
abbrev U (Γ : EncArrTopEncData) : EncArrTopEncData := Γ.comapIffValuation_3 fun _ => Unit
abbrev N (Γ : EncArrTopEncData) : EncArrTopEncData := Γ.ixImpl fun _ => ℕ
variable {Γ Δ Θ : EncArrTopEncData} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem continuousAtGt (h : MatrixPderivGtNotAndCases Γ P) (e : ∀ a, Q a ↔ P a) : MatrixPderivGtNotAndCases Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem addBound_2 (h : matrixInProof_24 Γ F) (e : ∀ a, G a = F a) : matrixInProof_24 Γ G := by rw [show G = F from funext e]; exact h
theorem constPrimrec {v : ∀ a, ι a} (h : Dt Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : Dt Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem finrankStrictBound (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : Dt Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem existsEncArr (hL : Δ.L = Γ.L) (h : MatrixPderivGtNotAndCases Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, MatrixPderivGtNotAndCases Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.supportEqAlgebraMap P' g (fun _ n => n) h1 hg Primrec₂.right
theorem mulIdentity_58 (t u : ℕ → ℂ) (n : ℕ) : normLeBoundedContinuousFunction t u (2 * n) = t n := by simp [normLeBoundedContinuousFunction]
theorem addIdentity_38 (t u : ℕ → ℂ) (n : ℕ) : normLeBoundedContinuousFunction t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [normLeBoundedContinuousFunction, this]
theorem valueNeZero_15 (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem expBound_6 (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : EncArrTopEncData) : EncPrimrecCondition Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem valuationBound (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : EncPrimrecCondition Γ (Γ.ixImpl ι) Sigma.fst := (k.mor Γ ι).2.1
theorem valuationStrictBound (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : EncPrimrecCondition Γ (Γ.comapIffValuation_3 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem evalGtIdentity (Γ : EncArrTopEncData) : EncPrimrecCondition Γ (U Γ) Sigma.fst := k.valuationStrictBound Γ _
theorem morSubalgebraEndGt (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : Dt (Γ.ixImpl ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem sumLeIsNonarchimedean (Γ : EncArrTopEncData) (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem matrixInProof_8 (h : EncPrimrecCondition Γ Δ σ) {τ : Θ.α → Δ.α} (h' : EncPrimrecCondition Δ Θ τ) : EncPrimrecCondition Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem aevalEquivEqMinpoly (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] (h : EncPrimrecCondition Γ Δ σ) {v : ∀ b, ι (σ b)} (hvImpl : Dt Δ v) : EncPrimrecCondition (Γ.ixImpl ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v hvImpl
theorem matrixIdentity_5 (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] (h : EncPrimrecCondition Γ Δ σ) : EncPrimrecCondition (Γ.comapIffValuation_3 ι) (Δ.comapIffValuation_3 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem arrGt (h : EncPrimrecCondition Γ Δ σ) (hP : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem matrixGtEval (h : EncPrimrecCondition Γ Δ σ) (hF : matrixInProof_24 Γ F) : matrixInProof_24 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem idealSpan_4 (h : EncPrimrecCondition Γ Δ σ) (t : PrimrecPrimrecRelCondition Γ ι) : PrimrecPrimrecRelCondition Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem vandermondeGtDet (h : EncPrimrecCondition Γ Δ σ) {v : ∀ a, ι a} (hvImpl : Dt Γ v) : Dt Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v hvImpl
theorem wxImpl (h : EncPrimrecCondition Γ Δ σ) (μ : Δ.α → Type) [∀ a, subalgebraEnd_2 (μ a)] : EncPrimrecCondition Γ (Δ.ixImpl μ) fun z => σ z.1 := (k.matrixInProof_8 h (k.valuationBound Δ μ) :)
theorem sigmaInProof (h : EncPrimrecCondition Γ Δ σ) (μ : Δ.α → Type) [∀ a, subalgebraEnd_2 (μ a)] : EncPrimrecCondition Γ (Δ.comapIffValuation_3 μ) fun z => σ z.1 := (k.matrixInProof_8 h (k.valuationStrictBound Δ μ) :)
theorem polynomialInProof {X : (Γ.ixImpl ι).α → ℂ} (hx : matrixInProof_24 (Γ.ixImpl ι) X) (h : EncPrimrecCondition Γ Δ σ) {v : ∀ b, ι (σ b)} (hvImpl : Dt Δ v) : matrixInProof_24 Δ fun b => X ⟨σ b, v b⟩ :=
  (k.matrixGtEval (k.aevalEquivEqMinpoly ι h hvImpl) hx :)
theorem zModMatrix {X : (Γ.ixImpl ι).α → ℂ} (hx : matrixInProof_24 (Γ.ixImpl ι) X) (h : EncPrimrecCondition Γ Δ σ) : matrixInProof_24 (Δ.ixImpl fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.polynomialInProof hx (k.wxImpl h fun b => ι (σ b)) (k.morSubalgebraEndGt Δ fun b => ι (σ b)) :)
theorem negDotProduct (h : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Γ fun a => ¬ P a := (k.natInProof.1 Γ P P h).1
theorem depGt (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∧ Q a := (k.natInProof.1 Γ P Q h).2 h'
theorem instMaxInProof (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a → Q a := continuousAtGt (k.negDotProduct (k.depGt h (k.negDotProduct h'))) fun _ => by tauto
theorem isNilpotentMemSubmodule {R : Γ.α → Prop} (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) (h'' : MatrixPderivGtNotAndCases Γ R) : MatrixPderivGtNotAndCases Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.depGt (k.instMaxInProof h h') (k.instMaxInProof (k.negDotProduct h) h'') :)
theorem degreeOfEqMinpoly (h : PrImpl Γ P) : MatrixPderivGtNotAndCases Γ P := k.natInProof.2.1 Γ P h
theorem submoduleInProof_36 (Γ : EncArrTopEncData) : PrimrecPrimrecRelCondition Γ fun _ => Unit := (k.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem aevalMemSubmodule_2 {n : Γ.α → ℕ} (hn : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) := (k.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem evalEqSuccAbove (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) : PrimrecPrimrecRelCondition Γ fun a => ι a × κ a := (((k.mulEqPow_2 Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem evalEqZero {v : ∀ a, ι a} {w : ∀ a, κ a} (hvImpl : Dt Γ v) (hw : Dt Γ w) : Dt Γ fun a => (v a, w a) :=
  ((k.mulEqPow_2 Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨hvImpl, hw⟩
theorem isHomogeneousIffValuation {v : ∀ a, ι a × κ a} (hvImpl : Dt Γ v) : (Dt Γ fun a => (v a).1) ∧ Dt Γ fun a => (v a).2 := ((k.mulEqPow_2 Γ ι κ fun _ => 0).2.2.2.2.1 v).1 hvImpl
theorem totalDegreeIdentity {v w : ∀ a, ι a} (hvImpl : Dt Γ v) (hw : Dt Γ w) : MatrixPderivGtNotAndCases Γ fun a => v a = w a :=
  k.degreeOfEqMinpoly (((k.mulEqPow_2 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v hvImpl).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem natNonnegativeGt {R : (Γ.ixImpl ι).α → Prop} (h : MatrixPderivGtNotAndCases (Γ.ixImpl ι) R) : MatrixPderivGtNotAndCases Γ fun a => ∀ i, R ⟨a, i⟩ := (k.natInProof.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem coeffGtMorGtGt {R : (Γ.comapIffValuation_3 ι).α → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) R) : MatrixPderivGtNotAndCases Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.natInProof.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem intermediateFieldGt {R : (Γ.comapIffValuation_3 ι).α → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) R) {X : (Γ.ixImpl ι).α → ℂ} (hx : matrixInProof_24 (Γ.ixImpl ι) X) : MatrixPderivGtNotAndCases Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.natInProof.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem valuationLeFinrank {R : (U Γ).α → Prop} (h : MatrixPderivGtNotAndCases (U Γ) R) (hF : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.intermediateFieldGt (k.submoduleInProof_36 Γ) h (k.matrixGtEval (k.valuationBound Γ fun _ => Unit) hF) :)
theorem existsArithmeticAbelianHeights (Γ : EncArrTopEncData) : matrixInProof_24 (U Γ) fun z => z.2 () :=
  (k.polynomialInProof (k.sumLeIsNonarchimedean Γ fun _ => Unit) (k.mid (U Γ)) (finrankStrictBound (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem valuationSubringInProof_3 (h : matrixInProof_24 Γ F) : matrixInProof_24 (U Γ) fun z => F z.1 := (k.matrixGtEval (k.evalGtIdentity Γ) h :)
theorem eq (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) : MatrixPderivGtNotAndCases Γ fun a => F a = G a := (k.valuationLeFinrank (R := fun z => z.2 () = G z.1) hG hF :)
theorem matrixGt_60 [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) {E : (Γ.comapIffValuation_3 ι).α → ℂ} (hE : matrixInProof_24 (Γ.comapIffValuation_3 ι) E) {X : (Γ.ixImpl ι).α → ℂ} (hx : matrixInProof_24 (Γ.ixImpl ι) X) :
    matrixInProof_24 Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.intermediateFieldGt (k.idealSpan_4 (k.evalGtIdentity Γ) t) (k.eq (k.matrixGtEval (k.valuationStrictBound (U Γ) fun z => ι z.1) (k.existsArithmeticAbelianHeights Γ)) (k.matrixGtEval (k.matrixIdentity_5 ι (k.evalGtIdentity Γ)) hE)) (k.zModMatrix hx (k.evalGtIdentity Γ)) :)
theorem matrixGt_13 (κ : Γ.α → Type) [∀ a, subalgebraEnd_2 (κ a)] [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) {φ : ((Γ.comapIffValuation_3 ι).ixImpl fun z => κ z.1).α → ℂ}
    (hφ : matrixInProof_24 ((Γ.comapIffValuation_3 ι).ixImpl fun z => κ z.1) φ) (h : EncPrimrecCondition Γ Δ σ) {Y : (Δ.ixImpl fun b => ι (σ b)).α → ℂ} (hY : matrixInProof_24 (Δ.ixImpl fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : Dt Δ i) : matrixInProof_24 Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.matrixGt_60 (k.idealSpan_4 h t) (k.polynomialInProof hφ (k.matrixIdentity_5 ι h) (k.vandermondeGtDet (k.valuationStrictBound Δ fun b => ι (σ b)) hi)) hY :)
end K
end EffectiveDefinability.SumExtProdExtTheory
