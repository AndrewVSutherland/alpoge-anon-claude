module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {Φ : Type} {r : ℕ}

theorem matrixAbsMul {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |matrixInProof_53 r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases hilImpl : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm hilImpl] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hilImpl)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [matrixInProof_53]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem leTransCompApply {r : ℕ} (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(revAevalIdentity v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [revAevalIdentity, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [revAevalIdentity, aevalIdentity_6, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((matrixInProof_53 r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((matrixInProof_53 r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((matrixInProof_53 r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast matrixAbsMul (hvImpl u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem addIdentity_250 (v : SpecAlgebraicClosureCarrier) (x y : Φ × Fin (r + 1) → ℤ) :
    polynomialIdentityGt_2 v (x + y) = polynomialIdentityGt_2 v x + polynomialIdentityGt_2 v y := by
  funext p
  cases v <;> simp [polynomialIdentityGt_2, revAevalIdentity, aevalIdentity_6, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem measureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem sumBound_101 {ι : Type} [Fintype ι] (E : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i, E i ω) ≤ ∑ i, eventProbability (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold eventProbability
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem addBound_371 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem zModBound_31 {N : ℕ} [NeZero N] {X : MixedSampleSpace → ZMod N} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    eventProbability (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.submoduleZModLePow hX hi hb

end ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3
