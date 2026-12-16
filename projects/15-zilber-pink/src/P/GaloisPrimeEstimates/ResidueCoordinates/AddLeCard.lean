module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace AbsEqNatAbsSumReprTheory

theorem sumBound_4 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, eventProbability (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem coordGt {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X) (j : D) :
    IsUniformLocal (fun ω => X ω j) :=
  ((iffCardSubmoduleIndep (E := fun (j : D) (ω : MixedSampleSpace) => X ω j)).1 hX).1 j

theorem matrixUpdateCol (b : Module.Basis D ℤ O) {t : O} {B : ℕ} (h : univSup_2 b t ≤ B) (j : D) :
    |((b.repr t j : ℤ) : ℝ)| ≤ B := by
  have h1 : (b.repr t j).natAbs ≤ B :=
    (Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)).trans h
  have h2 : |b.repr t j| ≤ (B : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  exact_mod_cast h2

theorem addIdentity_1215 (b : Module.Basis D ℤ O) {q : ℕ} (x : expIdentity D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    lieLeNorm b (expIdentity_3 b x t) = lieLeNorm b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [lieLeNorm, expIdentity_3, expIdentity_2, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end AbsEqNatAbsSumReprTheory

open AbsEqNatAbsSumReprTheory in
theorem addLeCard_2 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X)
    {t : MixedSampleSpace → O} (ht : Indep X t) {B : ℕ} (hB : ∀ ω, univSup_2 b (t ω) ≤ B) :
    eventProbability (fun ω => lieLeNorm b (expIdentity_3 b (X ω) (t ω)) ≠ lieLeNorm b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have hInrGt_2 : ∀ j, eventProbability (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (coordGt hX j)
      (ht.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => matrixUpdateCol b (hB ω) j)
  calc eventProbability _ ≤ eventProbability (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (addIdentity_1215 b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), eventProbability (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      sumBound_4 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((B : ℝ) / q) := Finset.sum_le_sum fun j _ => hInrGt_2 j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroFreeHalfPlane.Field
