module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.TellSetoid

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev ElimCondition (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def evalIdentity_2 (T : (∀ v, X v) → ℚ) (x : ElimCondition T) : ℚ := T x.1

def setoidInProof (T : (∀ v, X v) → ℚ) (v : V) : Setoid (ElimCondition T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem elimCondition_6 (hT : T ≠ 0) : Nonempty (ElimCondition T) :=
  let ⟨x, hx⟩ := Function.ne_iff.mp hT; ⟨⟨x, hx⟩⟩

theorem evalIdentityNeZero (hT : T ≠ 0) : evalIdentity_2 T ≠ 0 :=
  fun h => (elimCondition_6 hT).elim fun x => x.2 (congrFun h x)

theorem xIdentity_59 {x x' : ElimCondition T} (h : ∀ v, setoidInProof T v x x') : x = x' := Subtype.ext (funext h)

private theorem elimPosIdentity {P : Type} [Fintype P] (π : P → V) :
    (elimPos (evalIdentity_2 T) fun p x => x.1 (π p)) = elimPos T fun p x => x (π p) := by
  funext z
  unfold elimPos evalIdentity_2
  rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ => mt fun h => by simp [h],
    ← sum_subtype_eq_sum_filter, subtype_univ]

open Classical in
private theorem elimPosEqT : elimPos T (fun v (x : ∀ v, X v) => x v) = T := by
  funext z
  refine (Fintype.sum_eq_single z fun x hx => ?_).trans (by simp)
  exact if_neg fun h => hx (funext h).symm

variable (G : Flat)

theorem polynomialEqEvalIdentity [Nonempty V] (y : V → EuclideanPlane) : G.val (labelledTensor T y) = polynomialElimPos G (evalIdentity_2 T) y (setoidInProof T) := by
  have h := polynomialEqSetoid G (evalIdentity_2 T) (fun v x => x.1 v) y
  rwa [elimPosIdentity, elimPosEqT] at h

theorem polynomialEqEvalIdentity_2 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → EuclideanPlane) :
    G.val (labelledTensor (subalgebraInProof_23 T A) y) = polynomialElimPos G (evalIdentity_2 T) y fun p => setoidInProof T p.1 := by
  have h : subalgebraInProof_23 T A = elimPos T fun (p : V × A) x => x p.1 :=
    funext fun z => sum_congr rfl fun x _ => hqEq Iff.rfl
  rw [h, ← elimPosIdentity Prod.fst]
  apply polynomialEqSetoid

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem logEqSubmoduleCard (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    logInProof_26 T v = submoduleCard_2 (setoidInProof T v) := by
  unfold logInProof_26 submoduleCard_2
  congr 2
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange fun x : ElimCondition T => x.1 v)).symm

@[reducible] def mulActionElimCondition (h : EquivPermRangeChainData T ξ Y Γ ρ) : MulAction Γ (ElimCondition T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem setoidBound_5 (h : EquivPermRangeChainData T ξ Y Γ ρ) (e : E) :
    setoidInProof T (.inl false) ≤ setoidInProof T (.inr e) :=
  fun x x' hx => h.zXConditionY x.1 x'.1 x.2 x'.2 hx e

theorem setoidBound_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') :
    setoidInProof T (.inr e) ≤ setoidInProof T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem letIInProof_4 (h : EquivPermRangeChainData T ξ Y Γ ρ) (g : Γ) (x : ElimCondition T) :
    letI := mulActionElimCondition h; evalIdentity_2 T (g • x) = evalIdentity_2 T x :=
  h.inv g x.1

theorem letIInProof_14 (h : EquivPermRangeChainData T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := mulActionElimCondition h; TellCondition Γ (setoidInProof T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem letIInProof_16 (h : EquivPermRangeChainData T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := mulActionElimCondition h; TellCondition_2 Γ (setoidInProof T v) := by
  letI := mulActionElimCondition h
  have ho (s : Bool) : TellCondition_2 Γ (setoidInProof T (.inl s)) := fun x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [ho s, (ho false).mono (setoidBound_5 h e)]

end chain

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
