module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.SeparableCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height Real Module MvPolynomial AbcStatement Arithmetic.V.EffectiveForm CharZeroTrdegCondition DefsAppendTheory

def MvPolynomialRenameCondition_5 {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ Bounded g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def IdealMvPolynomialCondition_43 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsPrimeCondition_2 P → MvPolynomialRenameCondition_5 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), AevalCondition_7 P e →
      InjectiveCondition_2 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrank_4 (separableInProof_3 (S i) e (x i)) ≤ heightOneSpectrumValuation_20 S e x +
            (1 / (g + 1) : ℝ) * logHeightFinrank_4 (elimInProof_17 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def IdealMvPolynomialCondition_108 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsPrimeCondition_2 P → MvPolynomialRenameCondition_5 g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), AevalCondition_7 P e →
      InjectiveCondition_2 e → (∀ i a, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrank_4 (encardInProof_2 e (x i)) ≤ heightOneSpectrumValuation_10 e x +
            (1 / (g + 1) : ℝ) * logHeightFinrank_4 (elimInProof_17 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def IdealMvPolynomialCondition_94 (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsPrimeCondition_2 P → MvPolynomialRenameCondition_5 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      AevalCondition_7 P e → InjectiveCondition_2 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrank_4 (separableInProof_3 (S i) e (x i)) ≤ heightOneSpectrumValuation_20 S e x +
            (1 / (g + 1) : ℝ) * logHeightFinrank_4 (elimInProof_17 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def IdealMvPolynomialCondition_84 (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    IsPrimeCondition_2 P → MvPolynomialRenameCondition_5 g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      AevalCondition_7 P e → InjectiveCondition_2 e → (∀ i a, x i ≠ e a) →
        Exceptional (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, logHeightFinrank_4 (encardInProof_2 e (x i)) ≤ heightOneSpectrumValuation_10 e x +
            (1 / (g + 1) : ℝ) * logHeightFinrank_4 (elimInProof_17 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def corollariesInProof_404 (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def corollariesInProof_492 (B : ℕ → ℕ) (g : ℕ) : ℕ := B (corollariesInProof_404 g)

def corollariesInProof_389 (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (corollariesInProof_404 g) d

def corollariesInProof_381 (C : ℕ → ℕ) (g : ℕ) : ℕ := C (corollariesInProof_404 g)

def CorollariesCondition_587 : Prop := ∀ B C, AbcStatementPairCondition B C →
  IdealMvPolynomialCondition_43 (corollariesInProof_492 B) (corollariesInProof_389 C)

def CorollariesCondition_566 : Prop := ∀ B C, IdealMvPolynomialCondition_43 B C → IdealMvPolynomialCondition_108 B C

def ArithmeticCondition_618 : Prop := ∀ B C, Arithmetic.V.EffectiveLogDerivatives.PairMvPolynomialCondition B C →
  IdealMvPolynomialCondition_94 (corollariesInProof_492 B) (corollariesInProof_381 C)

def CorollariesCondition_556 : Prop :=
  ∀ B C, IdealMvPolynomialCondition_94 B C → IdealMvPolynomialCondition_84 B C

def ComputableCondition_132 : Prop :=
  Computable corollariesInProof_404 ∧ (∀ B : ℕ → ℕ, Computable B → Computable (corollariesInProof_492 B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (corollariesInProof_389 C)

end Corollaries
