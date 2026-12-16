import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix Module
open SiegelModularVarieties (Pt submoduleInProof_3)
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open SiegelOptimalBounds (ContainsSpecialLinearImpl)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : EvenAevalIdentityValuationData Γ ι) (L' : EvenAevalIdentityValuationData Γ κ)
def SubgroupIndexCondition (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, IsHomogeneousEvalCondition_4 a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def IndexMatrixCondition_2 (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, fractionRingAlgebraMap n (L.ρ s) = 1 → s ∈ Δ
def IndexMatrixCondition (c D : ℕ) : Prop := ∀ Δ, IndexMatrixCondition_2 L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => fractionRingAlgebraMap n (L.ρ s)).sum
def MatrixZModCondition (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, fractionRingAlgebraMap n (L.ρ s) = a
def TotientCardCondition (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (fractionRingAlgebraMap n (L.ρ s)).det)
def CardZModCondition (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => fractionRingAlgebraMap n (L.ρ s))
end

def AddSubmonoidProjCondition : Prop := KeepKeepData fun L L' => ∀ χ N, addSubmonoidInProof χ L → Proj (Hom (L.mprInProof L') (L.mprInProof L') ⊤) N → SubgroupIndexCondition L L' N
def MatrixZModCondition_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, adjoinEqA (ZMod n) a *ᵥ p = 0 → p = 0) → IsHomogeneousEvalCondition_4 a 1
def MatrixIsLieAbelianCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  IsRiemannForm j E → IsRiemannForm j' E → lieHull j = lieHull j' → IsLieAbelian (lieHull j) → j = j'
def MatrixIsLieAbelianCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', IsPeriodBasis Λ P j →
  IsPeriodBasis Λ P' j' → j * j = -1 ∧ (IsLieAbelian (lieHull j) → IsLieAbelian (lieHull j'))
def OneCondition_4 : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, IsAlgebraicInlIdentityCondition χ L E → ∃ (L' : EvenAevalIdentityValuationData Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ IsAlgebraicInlIdentityCondition χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * adjoinEqA ℝ E' = (t : ℝ) • (L.jᵀ * adjoinEqA ℝ E)⁻¹
def MatrixPosDefCondition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def AddSubgroupMatrixCondition_6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  ContainsSpecialLinearImpl R → card ι ≤ R → Small X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ finrankEqSubmodule 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def MatrixCoreCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : Pt h) (j : Matrix ι ι ℝ) E w, Sc h R → MatrixOverCondition j τ →
  Core τ X → IsRiemannForm j E → submoduleInProof_3 (1 / (card ι + 1).factorial) (jᵀ * adjoinEqA ℝ E) w →
    ∃ E₀, IsRiemannForm j E₀ ∧ ∀ a b, |E₀ a b| ≤ finrankEqSubmodule 24 R X
def OneCoreCondition : Prop := One fun L => ∀ h R X (τ : Pt h) χ, Sc h R → MatrixOverCondition L.j τ → Core τ X → addSubmonoidInProof χ L → FullImpl (L.mprInProof L) ⊤ X →
  ∃ E, IsAlgebraicInlIdentityCondition χ L E ∧ E.det ≤ finrankEqSubmodule 30 R X
def CardFiniteDimensionalCondition : Prop := ∀ (k : snocLast) (ι : Type) [Fintype ι] [DecidableEq ι] (L : EvenAevalIdentityValuationData (subgroupRingAut k) ι), card ι = 2 →
  FiniteDimensional ℚ k → intermediateFieldMatrix k L → TotientCardCondition L (finrank ℚ k)
def OneCardCondition : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → MatrixZModCondition L M → TotientCardCondition L D → CardZModCondition L (D * M ^ 4)
def OneCardCondition_2 : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → ContainsSpecialLinearImpl R → IndexMatrixCondition L (SiegelOptimalBounds.E k R) D →
  ∃ M, 0 < M ∧ M ≤ finrankEqSubmodule (k + 5) R D ∧ MatrixZModCondition L M

end TorsionPoints
