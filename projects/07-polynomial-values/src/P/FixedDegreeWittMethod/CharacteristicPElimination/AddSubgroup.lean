module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open MvPolynomial WittVectorDegrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem finsuppWeightIdentity_4 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    finsuppWeight_6 p g α i₀ (x + y) (b₁ + b₂) = finsuppWeight_6 p g α i₀ x b₁ + finsuppWeight_6 p g α i₀ y b₂ := by
  simp only [finsuppWeight_6, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem finsuppWeightIdentity_3 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    finsuppWeight_6 p g α i₀ y b = finsuppWeight_6 p g α i₀ x b + (y - x) := by
  simp only [finsuppWeight_6]
  ring

theorem finsuppWeightEqX {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    finsuppWeight_6 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [finsuppWeight_6]

theorem finsuppWeightEqPow_2 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    finsuppWeight_6 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [finsuppWeight_6, Finsupp.weight_apply, Finsupp.sum_single_index, analyticAtMatrix, mvPolynomialWittVector_3]

def addSubgroupInProof_51 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (mvPolynomialWittVector_2 R s m) where
  carrier := {Q | FinsuppWeightCoeffCondition p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : mvPolynomialWittVector_2 R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalDegreeTopCondition K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem qMemAddSubgroup (x : ℤ) (Q : mvPolynomialWittVector_2 R s m) :
    Q ∈ addSubgroupInProof_51 (p := p) Φ m g α i₀ x ↔ FinsuppWeightCoeffCondition p K Φ g α i₀ x Q :=
  Iff.rfl

theorem addSubgroupMembership_39 (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : mvPolynomialWittVector_2 R s m) ∈ addSubgroupInProof_51 (p := p) Φ m g α i₀ D := by
  rw [qMemAddSubgroup]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [finsuppWeightEqX]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem addSubgroupMembership_26 (v : Fin s × Fin m) :
    (X v : mvPolynomialWittVector_2 R s m) ∈ addSubgroupInProof_51 (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [qMemAddSubgroup]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : finsuppWeight_6 p g α i₀ ((α * ((v.2 : ℕ) + 1) - arithmeticSubmoduleMatrix_9 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [finsuppWeightEqPow_2]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem monotoneAddSubgroup : Monotone (addSubgroupInProof_51 (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [qMemAddSubgroup] at hQ ⊢
  intro b
  have e := finsuppWeightIdentity_3 (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (finsuppWeight_6 p g α i₀ x b).toNat ≤ (finsuppWeight_6 p g α i₀ y b).toNat) (hQ b).2⟩

theorem addSubgroupMvPolynomial_8 {x y : ℤ} {a b : mvPolynomialWittVector_2 R s m} (ha : a ∈ addSubgroupInProof_51 (p := p) Φ m g α i₀ x)
    (hb : b ∈ addSubgroupInProof_51 (p := p) Φ m g α i₀ y) : a * b ∈ addSubgroupInProof_51 (p := p) Φ m g α i₀ (x + y) := by
  rw [qMemAddSubgroup] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (finsuppWeight_6 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (finsuppWeight_6 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [finsuppWeightIdentity_4]
    by_cases h₁ : finsuppWeight_6 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : finsuppWeight_6 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (finsuppWeight_6 p g α i₀ x c₁ + finsuppWeight_6 p g α i₀ y c₂).toNat =
        (finsuppWeight_6 p g α i₀ x c₁).toNat + (finsuppWeight_6 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def addSubgroupInProof_53 : MulCompatibleAddSubgroups (mvPolynomialWittVector_2 R s m) where
  F := addSubgroupInProof_51 (p := p) Φ m g α i₀
  one := by
    simpa using addSubgroupMembership_39 (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := addSubgroupMvPolynomial_8 (p := p) Φ m g α i₀

theorem primeCharP_12 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], MonotoneCondition_3 p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨addSubgroupInProof_53 (p := p) Φ m g α i₀, monotoneAddSubgroup (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => addSubgroupMembership_39 (p := p) Φ m g α i₀ D r hr, fun v => addSubgroupMembership_26 (p := p) Φ m g α i₀ v⟩

end Arithmetic.WittVectorMethod.CharPAuxiliary
