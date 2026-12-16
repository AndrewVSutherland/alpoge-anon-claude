module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.SSupIdentity
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Telescope
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
open IsPretransitiveSegmentTheory
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem keyDisjointEq {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases hvImpl : v ∈ S <;> simp [hvImpl, h]

theorem polynomialBound_4 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane) (q : V) :
    F.val (labelledTensor T y) + ((Vleft fun v : (insert q S : Finset V) => y v) - Vleft fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (labelledTensor (rationalInProof {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if hvImpl : v ∈ S then ⟨v, hvImpl⟩ else ⟨u, hu⟩
  have hh : ∀ v (hvImpl : v ∈ S), h v = ⟨v, hvImpl⟩ := fun v hvImpl => by simp [h, hvImpl]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := polynomialBound_11 F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.leAntisymmLogEq (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.vleftIdentity, F.vleftIdentity] at key
  refine (add_le_add (F.valueNonnegNeIffLe Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact keyDisjointEq hS fun v hvImpl => by rw [hh v hvImpl]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = elimInProof_20 (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (IsRationalTensorRestriction.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, sMul, rationalInProof, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (keyDisjointEq hS fun v hvImpl => by rw [hh v hvImpl]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, sMul, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end ArithmeticProofFramework.FlatRealization
