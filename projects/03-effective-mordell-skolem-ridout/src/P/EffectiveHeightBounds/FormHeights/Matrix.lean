module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

section ofFnInProof_2

variable {K : Type} [Field K] {k r : ℕ}

def expInProof_13 (γ : Fin k → Kˣ) (n : Fin k → ℤ) : Kˣ := ∏ i, γ i ^ n i

def expInProof_30 (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (n : Fin k → ℤ) : K :=
  ∑ j, a j * (expInProof_13 (β j) n : K)

def expInProof_54 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r)) (j₀ : Fin r) (n : Fin k → ℤ) :
    Fin r → K :=
  fun j => if j ∈ I then ((expInProof_13 (β j) n / expInProof_13 (β j₀) n : Kˣ) : K) else 1

def ExpCondition_18 (f : (Fin k → ℤ) → K) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ), ∀ n, f n = expInProof_30 a β n

end ofFnInProof_2

def AddSubgroupCondition_7 {k : ℕ} (E : Set (Fin k → ℤ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin k → ℤ) (H : Fin m → AddSubgroup (Fin k → ℤ)),
    E = {x | ∃ l, x - c l ∈ H l}

def CardCondition_22 {ι R : Type} [AddCommMonoid R] (y : ι → R) (I : Finset ι) : Prop :=
  2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧ ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def ArithmeticRothCondition_43 {s L D : ℕ} (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ) (n : Fin s → ℕ) (z : Fin D → ℤ) : Prop :=
  ∀ r, ∑ i, C r i * (q i : ℤ) ^ n i + ∑ d, C' r d * z d = b r

def factorialInProof_34 (L H : ℕ) : ℕ := L.factorial * (H + 1) ^ L

def factorialInProof_126 (L H : ℕ) : ℕ := (L + 1) * factorialInProof_34 L H * (H + 1)

def rangeInProof_52 (A : ℕ → ℕ) (s : ℕ) : ℕ := ∑ m ∈ Finset.range (s + 1), A m

def rangeInProof_27 (A : ℕ → ℕ) (s G P : ℕ) : ℕ :=
  (2 * G ^ (s + 1) * P ^ (s + 1)) ^ rangeInProof_52 A s * G

def succMaxLe (A : ℕ → ℕ) (s L H : ℕ) : ℕ :=
  factorialInProof_34 L H + (factorialInProof_34 L H).factorial + (s + 2) * rangeInProof_27 A s (factorialInProof_126 L H) (H + 1)

def arithmeticRoth_73 (A : ℕ → ℕ) (s L H : ℕ) : ℕ := (H + 1) + s * (H + 1) * (H + 1) ^ succMaxLe A s L H

def factorialInProof_68 (A : ℕ → ℕ) (s L D H : ℕ) : ℕ :=
  succMaxLe A s L H + factorialInProof_34 L H +
    L * factorialInProof_34 L H * (arithmeticRoth_73 A s L H + D * (H + 1) * factorialInProof_34 L H)

section htsInProof_4

variable {K : Type} [Field K] {N k : ℕ}

def MatrixDiagonalCondition_3 (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) K)ˣ) (μ : Fin N → K),
    A = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal μ *
      ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)

def matrixInProof_348 (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (n : Fin k → ℤ) : Matrix (Fin N) (Fin N) K :=
  B 0 * (List.ofFn fun i : Fin k =>
    ((A i ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) * B i.succ).prod

end htsInProof_4

end Arithmetic.Roth.Subspace
