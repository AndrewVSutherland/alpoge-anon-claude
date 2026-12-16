module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField IsDedekindDomain Module Real AbcStatement
open Corollaries.CharZeroTrdegCondition Corollaries.IsSquareCosphericalTheory

def GenusConditionPlaceCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (mvPolynomialGtBit a b c z) + 4 * (1 + ht a + ht b + ht c)

def NumberFieldInjOnCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (mvPolynomialGtBit a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        mvPolynomialGtBit (mvPolynomialGtBit a b c a') (mvPolynomialGtBit a b c b') (mvPolynomialGtBit a b c c') (mvPolynomialGtBit a b c z) =
          mvPolynomialGtBit a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → CorollariesCondition_28 σ S → CorollariesCondition_28 σ (mvPolynomialGtBit a b c '' (S \ {c}))) ∧
      ∀ B, EncardCondition σ S B → EncardCondition σ (mvPolynomialGtBit a b c '' (S \ {c})) B

def NumberFieldHouseCondition_9 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def NumberFieldMvPolynomialCondition_130 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def NumberFieldFinrankCondition_323 : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def CorollariesCondition_486 : Prop := NumberFieldHouseCondition_9 → NumberFieldMvPolynomialCondition_130 → NumberFieldFinrankCondition_323

def NumberFieldFinrankCondition_330 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def CorollariesCondition_415 : Prop := NumberFieldHouseCondition_9 → NumberFieldFinrankCondition_330

def corollariesInProof_97 (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def NumberFieldFinrankCondition_357 : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ corollariesInProof_97 j

def CorollariesCondition_359 : Prop := NumberFieldHouseCondition_9 → NumberFieldFinrankCondition_357

def NumberFieldFinrankCondition_282 (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, InjectiveCondition_2 e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, logHeightFinrank_4 (encardInProof_2 e (x i)) ≤ heightOneSpectrumValuation_10 e x +
          1 / ((t : ℝ) + 1) * logHeightFinrank_4 (elimInProof_17 e x) + (log |(discr L : ℝ)| / d + C)

def EncardCondition_3 : Prop :=
  IdealMvPolynomialCondition_32 encardInProof_3 → ∀ N k d t : ℕ, ∃ n C : ℕ, NumberFieldFinrankCondition_282 N k d t n C

def NumberFieldInjectiveCondition_16 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    InjectiveCondition_2 e → InjectiveCondition_2 e' → (∀ i a, x i ≠ e a) →
      heightOneSpectrumValuation_10 e x ≤ heightOneSpectrumValuation_13 e + heightOneSpectrumValuation_13 e' +
          ∑ i, (logHeightFinrank_4 (encardInProof_2 e (x i)) - integralIdentityCoeffIdentity e e' (x i)) ∧
        logHeightFinrank_4 (elimInProof_17 e x) ≤ encardInProof e + ∑ i, ht (x i)

def NumberFieldInjectiveCondition_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), InjectiveCondition_2 e →
    heightOneSpectrumValuation_13 e ≤ (4 * N + 2) * encardInProof e + 2 * N ^ 2

def NumberFieldFinrankCondition_165 (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    InjectiveCondition_2 e → InjectiveCondition_2 e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      integralIdentityCoeffIdentity e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + encardInProof e + encardInProof e' + log |(discr K : ℝ)|) + C

def LiftCondition_185 : Prop :=
  NumberFieldInjectiveCondition_16 → NumberFieldInjectiveCondition_13 → ∀ M d t n C : ℕ,
    NumberFieldFinrankCondition_282 M ((4 * M + 3) * (t + 1)) d t n C →
      NumberFieldFinrankCondition_165 M d t (n + M) (4 * M ^ 2 + C)

def NumberFieldFinrankCondition_221 (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → CorollariesCondition_28 σ S → EncardCondition σ S B → InjectiveCondition_2 e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (mvPolynomialGtBit (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def CorollariesCondition_282 : Prop :=
  NumberFieldFinrankCondition_323 → NumberFieldMvPolynomialCondition_85 → NumberFieldInjectiveCondition_3 → NumberFieldFinrankCondition_330 → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → NumberFieldFinrankCondition_165 (m ^ 2) 2 t R C →
      NumberFieldFinrankCondition_221 B (m ^ 2) (2 * m) R (C + 10)

def NumberFieldFinrankCondition_136 (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    CorollariesCondition_28 σ S → EncardCondition σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ mvPolynomialGtBit a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def corollariesInProof_103 (M R C : ℕ) : ℕ := R + M ^ 4 + corollariesInProof_97 (138 * C + 136) + M + 3

def LiftCondition_199 : Prop :=
  GenusConditionPlaceCondition → NumberFieldInjOnCondition → NumberFieldFinrankCondition_357 → ∀ B M n R C : ℕ,
    NumberFieldFinrankCondition_221 B M n R C → NumberFieldFinrankCondition_136 B n (corollariesInProof_103 M R C)

end Corollaries.RationalDistanceSets
