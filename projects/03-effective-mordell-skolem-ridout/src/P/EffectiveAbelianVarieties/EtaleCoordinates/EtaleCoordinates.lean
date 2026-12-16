import P.EffectiveAbelianVarieties.ComplexUniformization.OpensScheme

namespace AllData

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AlgebraicNumberSetting
variable {K F : snocLast}

structure EtaleCoordinates (X : OverSpecGrpGaloisData K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ Pt X σ, OpensSurjSurjectiveData t u

def EtaleCoordinatesCondition_13 : Prop := ∀ (K : snocLast) (X : OverSpecGrpGaloisData K), Nonempty (EtaleCoordinates X)

def OpensDimCondition : Prop :=
  ∀ (K : snocLast) (X : OverSpecGrpGaloisData K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ Pt X σ), OpensSurjSurjectiveData t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def IsAlgClosedCardCondition : Prop :=
  ∀ (K : snocLast) (X : OverSpecGrpGaloisData K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := Pt X i) n).ker = n ^ (2 * dim X)

end AllData
