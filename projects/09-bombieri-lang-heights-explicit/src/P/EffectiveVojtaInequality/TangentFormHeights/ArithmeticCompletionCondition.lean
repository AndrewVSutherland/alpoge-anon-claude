module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.CompletionCondition

open MvPolynomial

def InfiniteMvPolynomialCondition_8 (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def InfiniteMvPolynomialCondition_9 (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin (q + 1)) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    (∃ a, (f a).coeff (Finsupp.single 0 m) = 1) →
    ∀ g : MvPolynomial (Fin (q + 1)) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def mvPolynomialInProof_108 {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => ∑ j, C (A i j) * X j

def mvPolynomialInProof_439 {K : Type} [Field K] {q : ℕ} (m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K) : MvPolynomial (Fin q) K :=
  (finSuccEquiv K q f).resultant (finSuccEquiv K q g) m m

def ArithmeticCompletionCondition : Prop := ∀ m, InfiniteMvPolynomialCondition_8 0 m 1

def ArithmeticCompletionCondition_2 : Prop := ∀ q N, InfiniteMvPolynomialCondition_8 (q + 1) 0 N

def IdealMvPolynomialCondition_59 : Prop :=
  ∀ (K : Type) [Field K] (q N N' : ℕ) (J : Ideal (MvPolynomial (Fin q) K)), N ≤ N' →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ J) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N' → g ∈ J

def MatrixMvPolynomialCondition_32 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K),
    mvPolynomialInProof_108 B (mvPolynomialInProof_108 A f) = mvPolynomialInProof_108 (A * B) f ∧ mvPolynomialInProof_108 1 f = f ∧
    (∀ m, f.IsHomogeneous m → (mvPolynomialInProof_108 A f).IsHomogeneous m) ∧
    (∀ (L : Type) [Field L] [Algebra K L] (t : Fin n → L),
      aeval t (mvPolynomialInProof_108 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f) ∧
    (∀ (m : ℕ) (h : 0 < n), f.IsHomogeneous m →
      (mvPolynomialInProof_108 A f).coeff (Finsupp.single ⟨0, h⟩ m) = eval (fun i => A i ⟨0, h⟩) f)

def InfiniteMvPolynomialCondition_5 : Prop := MatrixMvPolynomialCondition_32 → ∀ q m N, InfiniteMvPolynomialCondition_9 q m N → InfiniteMvPolynomialCondition_8 (q + 1) m N

def MvPolynomialIsHomogeneousCondition_62 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → f.IsHomogeneous m →
    g.IsHomogeneous m → rename Fin.succ (mvPolynomialInProof_439 m f g) ∈ Ideal.span {f, g}

def MvPolynomialIsHomogeneousCondition_82 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), f.IsHomogeneous m →
    g.IsHomogeneous m → (mvPolynomialInProof_439 m f g).IsHomogeneous (m * m)

def IsAlgClosedMvPolynomialCondition_4 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [IsAlgClosed L] [Algebra K L] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K),
    0 < m → f.IsHomogeneous m → f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous m → ∀ t : Fin q → L,
    aeval t (mvPolynomialInProof_439 m f g) = 0 → ∃ T : L, aeval (Fin.cons T t) f = 0 ∧ aeval (Fin.cons T t) g = 0

def CharZeroPiFinsetCondition : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (ι : Type) [Fintype ι] (m : ℕ) (s : Fin (m + 1) ↪ K)
    (c : Finset (ι → L)), c.card ≤ m → 0 ∉ c → ∃ u : ι → Fin (m + 1), ∀ w ∈ c, ∑ a, algebraMap K L (s (u a)) * w a ≠ 0

def MvPolynomialIsHomogeneousCondition_67 : Prop :=
  ∀ (K : Type) [Field K] (q m D : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → m ≤ D → f.IsHomogeneous m →
    f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous D →
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (r : Fin m → MvPolynomial (Fin q) K), (∀ j, (r j).IsHomogeneous (D - j)) ∧
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (r j)

def ArithmeticCompletionCondition_3 : Prop :=
  IdealMvPolynomialCondition_59 → MvPolynomialIsHomogeneousCondition_62 → MvPolynomialIsHomogeneousCondition_82 → IsAlgClosedMvPolynomialCondition_4 → CharZeroPiFinsetCondition → MvPolynomialIsHomogeneousCondition_67 →
    ∀ q m N, 0 < m → 0 < N → InfiniteMvPolynomialCondition_8 q (m ^ 2) N → InfiniteMvPolynomialCondition_9 q m (N + m - 1)

end Arithmetic.TangentFormHeights.CompletionCondition
