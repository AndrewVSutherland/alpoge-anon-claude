module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import P.AbcPolynomialMethod.GeneralPosition.IhAtom

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

def subalgebraMvPolynomial_2 {α : Type} : submoduleInProof_6 α → ℕ
  | .atom _ => 1
  | .sup x y => subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y
  | .inf x y => subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y
theorem atomSupEq {α β : Type} (f : α → β) (x : submoduleInProof_6 α) : subalgebraMvPolynomial_2 (x.map f) = subalgebraMvPolynomial_2 x := by
  induction x <;> simp_all [subalgebraMvPolynomial_2, submoduleInProof_6.map, submoduleInProof_6.accCard]

variable {L L' : Type} [CompleteRankLattice L] [CompleteRankLattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem oneBound_17 (x : submoduleInProof_6 α) : 1 ≤ subalgebraMvPolynomial_2 x := by
  induction x <;> simp only [subalgebraMvPolynomial_2] <;> omega

private theorem addBound_200 (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊔ b) (a' ⊔ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe_2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a a' b]

private theorem addBound_156 (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊓ b) (a' ⊓ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a a' b]

private theorem relLeAdd_2 (a a' b b' : L) :
    |RealValuedLattice.rel a b - RealValuedLattice.rel a' b'| ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  rw [abs_le, RealValuedLattice.relIdentity_2, RealValuedLattice.relIdentity_2]
  constructor <;> linarith [RealValuedLattice.relBound_2 a a' b, RealValuedLattice.relBound_2 a' b' b,
    RealValuedLattice.relBound_2 a' a b', RealValuedLattice.relBound_2 a b b', RealValuedLattice.relNonneg a a',
    RealValuedLattice.relNonneg a' a, RealValuedLattice.relNonneg b b', RealValuedLattice.relNonneg b' b]

private theorem mulBoundInProof_213 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    RealValuedLattice.rankDistance (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, hO', hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := RealValuedLattice.val_sup_add_val_inf (f S) (f S')
  have m₂ := RealValuedLattice.val_sup_add_val_inf S S'
  rw [← inf S S' hO'] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO hO') (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ hO' hM')
  linarith

private theorem eNonneg {x : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (RealValuedLattice.valueNonneg_8 _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem evalLeMul_4 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      RealValuedLattice.rankDistance (f (x.eval s)) (x.eval b) ≤ (5 * subalgebraMvPolynomial_2 x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, derivationRatFunc_2⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, valueEqZero_14⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2]; push_cast
    linarith [mulBoundInProof_213 inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, addBound_200 (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), RealValuedLattice.relBound_4 (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, derivationRatFunc_2⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, valueEqZero_14⟩ := ihy hx.2
    have := addBound_156 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := eNonneg hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2]; rw [inf _ _ hY]; push_cast; linarith

theorem relEval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : submoduleInProof_6 α}
    (hx : x.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e)
    (hy : y.ForAllDataInProof fun a => (O ≤ s a ∧ s a ≤ M) ∧ RealValuedLattice.rankDistance (f (s a)) (b a) ≤ e) :
    |RealValuedLattice.rel (x.eval s) (y.eval s) - RealValuedLattice.rel (x.eval b) (y.eval b)| ≤
      5 * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * e := by
  obtain ⟨⟨hX, hX'⟩, derivationRatFunc_2⟩ := evalLeMul_4 inf len hx
  obtain ⟨⟨hY, hY'⟩, valueEqZero_14⟩ := evalLeMul_4 inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (relLeAdd_2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := eNonneg hx
  rw [abs_le]; unfold RealValuedLattice.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
