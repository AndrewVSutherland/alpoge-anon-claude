module
public import P.DiophantineApplications.AbcStatementSettings.CorollariesCondition
public import P.DiophantineApplications.AbcStatementSettings.ArithmeticCondition2
public import P.DiophantineApplications.AbcStatementSettings.InjectiveConditionHyperbolic
public import P.DiophantineApplications.AbcStatementSettings.Local
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition3

@[expose] public section

namespace Corollaries.EncardCoprimeTwoLeftTheory
open NumberField Height Real Module Polynomial Arithmetic.SuperellipticCurves Corollaries.ModelValuationSubringFieldAdjoinData

def corollariesInProof_431 (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def corollariesInProof_499 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (corollariesInProof_431 k) + B e ((2 * k + 8) * (G (corollariesInProof_431 k + e) * (1 + Λ) + e))

def corollariesInProof_497 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (corollariesInProof_499 G B (s - 2) e Λ + corollariesInProof_499 G B (s - 3) e Λ) + s

def corollariesInProof_440 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := corollariesInProof_499 G B 3 1 0 + 5

def NumberFieldFinrankCondition_99 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def AevalIdentityCondition_6 {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, aevalIdentity_39 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * aevalIdentity_39 ρ x

def HyperbolicNumberFieldCondition_4 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, HyperbolicImpl N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), InjectiveAevalIdentityCondition ρ →
    ∀ (c : L) (X : Finset L), AevalIdentityCondition_6 N ρ c X → G (corollariesInProof_431 k) < X.card → ∃ x ∈ X,
      logHeightAevalIdentity ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (corollariesInProof_431 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def HyperbolicNumberFieldCondition_5 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, HyperbolicImpl N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), InjectiveAevalIdentityCondition ρ →
    ∀ (c : L) (X : Finset L), AevalIdentityCondition_6 N ρ c X → G (corollariesInProof_431 k) < X.card → logHeightInProof_4 ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (corollariesInProof_431 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def HyperbolicNumberFieldCondition_3 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, HyperbolicImpl N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, InjectiveAevalIdentityCondition ρ → ∀ (c : L) (X : Finset L), AevalIdentityCondition_6 N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def HyperbolicConditionNumberField_2 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, HyperbolicCondition_2 N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (evalInProof_18 N f).encard ≤ B N s (finrank ℚ F) Λ

def InjectiveIsSquareCondition_3 (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def IsSquareEncardCondition_3 (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def AevalNatDegreeCondition (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, InjectiveAevalIdentityCondition ρ → ∀ (x₀ : L) (X : Finset L), aevalIdentity_39 ρ x₀ ≠ 0 → (∀ x ∈ X, aevalIdentity_39 ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, logHeightAevalIdentity ρ x ≤ normFinrank_2 (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + logHeightInProof_4 ρ + finrank ℚ L) / t + E

def NumberFieldInfinitePlaceCondition_20 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def NumberFieldLogHeightCondition_26 : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (aevalIdentity_13 ρ a - aevalIdentity_13 ρ b) + ∑ b, logHeight₁ (x₀ - aevalIdentity_13 ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - aevalIdentity_13 ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + logHeightInProof_4 ρ + finrank ℚ L)

def ErrNumberFieldCondition_5 : Prop := NumberFieldInfinitePlaceCondition_20 → NumberFieldLogHeightCondition_26 →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), MvPolynomialTotalDegreeCondition_19 N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      AevalNatDegreeCondition L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def NumberFieldFinrankCondition_306 : Prop := NumberFieldAevalIdentityCondition_2 → NumberFieldAevalIdentityCondition → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], AevalNatDegreeCondition L k (G (corollariesInProof_431 k)) (2 * (k + 4) * (6 * k + 11))
    (G (corollariesInProof_431 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → HyperbolicNumberFieldCondition_4 G

def CorollariesCondition_672 : Prop := NumberFieldAevalIdentityCondition_2 → ∀ G : ℕ → ℕ, HyperbolicNumberFieldCondition_4 G →
  HyperbolicNumberFieldCondition_5 G ∧ ∀ B, NumberFieldFinrankCondition_99 B → HyperbolicNumberFieldCondition_3 (corollariesInProof_499 G B)

def InjectiveConditionCondition_3 : Prop := InjectiveAevalIdentityCondition_2 → InjectiveCondition_8 → ∀ G B, HyperbolicNumberFieldCondition_3 (corollariesInProof_499 G B) →
  HyperbolicConditionNumberField_2 (corollariesInProof_497 G B)

def CorollariesCondition_584 : Prop := InjectiveAevalIdentityCondition_2 → ∀ G B, HyperbolicNumberFieldCondition_3 (corollariesInProof_499 G B) → InjectiveIsSquareCondition_3 (corollariesInProof_440 G B)

def CorollariesCondition_542 : Prop := ∀ B, InjectiveIsSquareCondition_3 B → IsSquareEncardCondition_3 B

def ComputableCondition_127 : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => corollariesInProof_497 G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem hyperbolicGtAck (h₁ : NumberFieldInfinitePlaceCondition_20) (h₂ : NumberFieldLogHeightCondition_26) (h₃ : ErrNumberFieldCondition_5) (h₄ : NumberFieldFinrankCondition_306)
    (h₅ : CorollariesCondition_672) (h₆ : InjectiveConditionCondition_3) (h₇ : CorollariesCondition_584) (h₈ : CorollariesCondition_542)
    (config : NumberFieldAevalIdentityCondition_2) (meet : NumberFieldAevalIdentityCondition) (affine : InjectiveAevalIdentityCondition_2) (drop : InjectiveCondition_8)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : CorollariesCondition_4 G) (count : NumberFieldFinrankCondition_99 B) :
    HyperbolicNumberFieldCondition_4 G ∧ HyperbolicNumberFieldCondition_5 G ∧ HyperbolicConditionNumberField_2 (corollariesInProof_497 G B) ∧ InjectiveIsSquareCondition_3 (corollariesInProof_440 G B) ∧
      IsSquareEncardCondition_3 (corollariesInProof_440 G B) := by
  have mvPolynomialLeFinrank : HyperbolicNumberFieldCondition_4 G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (corollariesInProof_431 k) (by positivity) (le_of_eq (by unfold corollariesInProof_431; ring)) L trivial
  have twist := (h₅ config G mvPolynomialLeFinrank).2 B count
  exact ⟨mvPolynomialLeFinrank, (h₅ config G mvPolynomialLeFinrank).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem HyperbolicConditionNumberField_2.rangeExplicitConstantsForm {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : HyperbolicConditionNumberField_2 B) : NumberFieldPolynomialCondition_23 := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold HyperbolicCondition_2 HyperbolicImpl
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem corollariesInProof_523 {B : ℕ} (q : InjectiveIsSquareCondition_3 B) (h : IsSquareEncardCondition_3 B) :
    SubmoduleConditionDetCondition.InjectiveIsSquareCondition ∧ SubmoduleConditionDetCondition.IsSquareEncardCondition ∧ SubmoduleConditionDetCondition.EncardIsSquareCondition ∧
      SubmoduleConditionDetCondition.IsSquareEncardCondition_2 ∧ SubmoduleConditionDetCondition.InjectiveIsSquareCondition_2 ∧ SubmoduleConditionDetCondition.InjectiveEncardCondition :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end Corollaries.EncardCoprimeTwoLeftTheory
