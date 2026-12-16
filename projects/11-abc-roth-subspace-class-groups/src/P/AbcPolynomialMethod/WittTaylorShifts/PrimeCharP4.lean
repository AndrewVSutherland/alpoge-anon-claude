import P.AbcPolynomialMethod.WittTaylorShifts.CoordBlowupSubst

noncomputable section

namespace ExplicitBounds.PrimeCharPCondition_6

open MvPolynomial WittVectorDegrees

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def arithmeticSubmoduleMatrix_9 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def finsuppWeight_6 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (SharpInequalityReduction.elimInProof_12 p) b +
    ∑ i, (arithmeticSubmoduleMatrix_9 g i₀ i : ℤ) * Finsupp.weight (SharpInequalityReduction.natCastNonneg p i) b

def FinsuppWeightCoeffCondition {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) : Prop :=
  ∀ b, (finsuppWeight_6 p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (finsuppWeight_6 p g α i₀ x b).toNat

section ParWidthFactorialBoundTestData

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem finsuppWeightIdentity_4 (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    finsuppWeight_6 p g α i₀ (x + y) (b₁ + b₂) = finsuppWeight_6 p g α i₀ x b₁ + finsuppWeight_6 p g α i₀ y b₂ := by
  simp only [finsuppWeight_6, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem finsuppWeightIdentity_3 (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    finsuppWeight_6 p g α i₀ y b = finsuppWeight_6 p g α i₀ x b + (y - x) := by
  simp only [finsuppWeight_6]
  ring

private theorem finsuppWeightEqX (x : ℤ) : finsuppWeight_6 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [finsuppWeight_6]

private theorem finsuppWeightEqPow_2 (x : ℤ) (v : Fin s × Fin m) :
    finsuppWeight_6 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [finsuppWeight_6, Finsupp.weight_apply, Finsupp.sum_single_index, SharpInequalityReduction.elimInProof_12,
      SharpInequalityReduction.natCastNonneg]

end ParWidthFactorialBoundTestData

section EtaleCoordinatesGenusCondition

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem coeffCAbsurd_2 {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    FinsuppWeightCoeffCondition p K Φ g α i₀ D (C r : SharpInequalityReduction.mvPolynomialInProof_51 R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [finsuppWeightEqX]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem keyFinsuppWeight {x y : ℤ} {P Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m}
    (hP : FinsuppWeightCoeffCondition p K Φ g α i₀ x P) (hQ : FinsuppWeightCoeffCondition p K Φ g α i₀ y Q) :
    FinsuppWeightCoeffCondition p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (finsuppWeight_6 p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (finsuppWeight_6 p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [finsuppWeightIdentity_4]
    by_cases h₁ : finsuppWeight_6 p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : finsuppWeight_6 p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end EtaleCoordinatesGenusCondition

def primeCharP_12 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) (m g α : ℕ) (i₀ : Fin s) :
    MulCompatibleAddSubgroups (SharpInequalityReduction.mvPolynomialInProof_51 R s m) where
  F x :=
    { carrier := {Q | FinsuppWeightCoeffCondition p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show FinsuppWeightCoeffCondition p K Φ g α i₀ 0 1 by simpa using coeffCAbsurd_2 Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := keyFinsuppWeight Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : SharpInequalityReduction.SpaceSubmoduleMonoParentData K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem iffIff_3 (x : ℤ) (Q : SharpInequalityReduction.mvPolynomialInProof_51 R s m) :
    Q ∈ (primeCharP_12 p K Φ m g α i₀).F x ↔ FinsuppWeightCoeffCondition p K Φ g α i₀ x Q :=
  Iff.rfl

theorem monotoneInProof_27 : Monotone (primeCharP_12 p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [iffIff_3] at hQ ⊢
  intro b
  have e := finsuppWeightIdentity_3 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem coeffCAbsurdMem (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : SharpInequalityReduction.mvPolynomialInProof_51 R s m) ∈ (primeCharP_12 p K Φ m g α i₀).F D :=
  coeffCAbsurd_2 Φ g α i₀ hr

theorem powMembership_22 (v : Fin s × Fin m) :
    (X v : SharpInequalityReduction.mvPolynomialInProof_51 R s m) ∈ (primeCharP_12 p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [iffIff_3]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : finsuppWeight_6 p g α i₀
        ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [finsuppWeightEqPow_2]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end ExplicitBounds.PrimeCharPCondition_6
