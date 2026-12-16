import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open MvPolynomial Arithmetic.V.EffectiveForm

namespace LiftExplicitBoundsCondition_3

def matrixEqFinitePlace (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem monotoneInProof_77 : Monotone matrixEqFinitePlace := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem nBound_22 (g : ℕ) : g ≤ matrixEqFinitePlace g := by
  unfold matrixEqFinitePlace
  nlinarith

theorem leTransUnfoldLe {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : matrixEqFinitePlace b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold matrixEqFinitePlace
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powLeJump_9 {G : ℕ → ℕ} (hG : ValuationCondition G) {k g : ℕ} (hk : k ≤ g) :
    matrixEqFinitePlace^[k] g ≤ jump G g := by
  have hidImpl : id ≤ G := fun b => le_trans (nBound_22 b) (leTransUnfoldLe hG b)
  have hPowEqLeTrans_5 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le hidImpl 99 g)
  calc matrixEqFinitePlace^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le monotoneInProof_77 (leTransUnfoldLe hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le hidImpl hPowEqLeTrans_5 g
    _ = jump G g := rfl

theorem consInProof_33 {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem mvPolynomialBoundedDegree_4 (bGt : MvPolynomialBoundedDegreeCondition) (roots : AbsoluteValueDualNumberTheory.MvPolynomialBoundedDegreeCondition_16) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → Bounded g H →
      ∃ R : MvPolynomial τ ℤ, Bounded (matrixEqFinitePlace^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = AbsoluteValueDualNumberTheory.matrixInProof_74 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (bGt (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((bGt (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : Bounded (matrixEqFinitePlace g) R₁ :=
      (bGt (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, hvImpl⟩ := ih (matrixEqFinitePlace g) d τ u R₁ (by have := nBound_22 g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [hvImpl A z y hy, consInProof_33]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end LiftExplicitBoundsCondition_3

theorem bGtRoots_2 : AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_3 := by
  intro bGt roots G G' hJImpl g d k τ u H hdk hH
  obtain ⟨R, hR, hvImpl⟩ := LiftExplicitBoundsCondition_3.mvPolynomialBoundedDegree_4 bGt roots k g d τ u H hdk hH
  refine ⟨R, (bGt τ τ _ _ R R).1 ?_ hR, hvImpl⟩
  calc LiftExplicitBoundsCondition_3.matrixEqFinitePlace^[k] g ≤ jump G g :=
        LiftExplicitBoundsCondition_3.powLeJump_9 hJImpl.1 (by omega)
    _ ≤ G' g := hJImpl.2 g

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory
