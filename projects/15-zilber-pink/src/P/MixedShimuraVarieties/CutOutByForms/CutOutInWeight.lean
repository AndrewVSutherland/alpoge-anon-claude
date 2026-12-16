import P.MixedShimuraVarieties.MixedShimuraData.Datum

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura

variable {n : ℕ}

def matrixInProof_38 (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def MatrixDerivationCondition (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ matrixInProof_38 s D.w ∧ D.u ≤ Submodule.span ℚ {x ∈ D.u | matrixInProof_38 s x}

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.ArithmeticActionCondition_2 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
    ∀ γ : GL (Fin n) ℤ, MixedShimura.ArithmeticActionCondition_2 D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, matrixInProof_38 δ χ ∧ MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop := OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (formsLe D μ₀ Γ δ) V

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop := OptimalSubvarieties.Optimal (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ) V W

def Comp (W Z : Set (Fin n → ℂ)) : Prop := Maximal (fun Y => OptimalSubvarieties.Subvariety (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) Y ∧ Y ⊆ Z) W

def OptimalBound (C : ℕ → ℕ) : Prop := ∀ V, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V → (∃ δ, CutOutInWeight D μ₀ Γ δ V) ∧
  ∀ δ, CutOutInWeight D μ₀ Γ δ V → {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, OptimalWithin D μ₀ Γ V W → ∃ Z, CutOutInWeight D μ₀ Γ (C δ) Z ∧ Comp D μ₀ Γ W Z

def EffectiveBound : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ MixedShimura.pts D → MatrixDerivationCondition D s → Index D μ₀ Γ s → OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)

def SubgroupPtsCondition_3 : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  μ₀ ∈ MixedShimura.pts D → MatrixDerivationCondition D s → Index D μ₀ Γ s →
    (∀ x ∈ grImpl D.L D.w ℚ 0, (∀ v ∈ grImpl D.L D.w ℚ 1 ∪ grImpl D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
      OptimalBound D μ₀ Γ fun δ => ack 14 (δ + s + 1)

def SubgroupPtsCondition_2 : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
  μ₀ ∈ MixedShimura.pts D → MixedShimura.DimCondition D μ₀ Γ → ∃ C, OptimalBound D μ₀ Γ C

end MixedShimuraBounds
