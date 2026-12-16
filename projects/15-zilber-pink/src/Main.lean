import P.GaloisGaussianGeometry.BaseGeometryExistence.FullCardIdentity

open UniqueFactorizationMonoid

theorem coprimeLeRadical :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  ArithmeticProofFramework.fullCardIdentity
