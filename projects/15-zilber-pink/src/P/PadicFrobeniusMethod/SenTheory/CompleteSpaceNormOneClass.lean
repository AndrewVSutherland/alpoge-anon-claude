import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.SenOperators
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure SubringGenEvalCanData where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [mulNotMemNonunits : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [grImpl : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] SubringGenEvalCanData.r SubringGenEvalCanData.al SubringGenEvalCanData.mulNotMemNonunits SubringGenEvalCanData.on SubringGenEvalCanData.grImpl
variable {p} (S : SubringGenEvalCanData p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def matrixInProof_2 {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace SubringGenEvalCanData
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def subgroupRingAut (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def MvPolynomialTotalDegreeCondition (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, matrixInProof_2 ε (ρ g - 1)
def submoduleInProof_69 (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def MatrixMatrixCondition_2 (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.subgroupRingAut N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    matrixInProof_2 (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure subalgebraPowerSeries (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  inlEqMvPolynomial : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  aevalIdentity_3 : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  smImpl : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.subgroupRingAut N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.subgroupRingAut (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  rtImpl : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.subgroupRingAut S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.subgroupRingAut ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end SubringGenEvalCanData
def LieRingLieAlgebraCondition (Q : ∀ {p : ℕ} [Fact p.Prime], SubringGenEvalCanData p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : SubringGenEvalCanData p) ζ A,
  CompleteSpace S.Λ → S.subalgebraPowerSeries ζ A → Q S
def MatrixCondition_27 (Q : ∀ {p : ℕ} [Fact p.Prime] (S : SubringGenEvalCanData p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := LieRingLieAlgebraCondition fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def KerCondition : Prop := LieRingLieAlgebraCondition fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.subgroupRingAut (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.subgroupRingAut (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def SubmoduleCondition_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : SubringGenEvalCanData p) ζ A, S.subalgebraPowerSeries ζ A → ∀ x, S.subgroupRingAut ⊤ x → x ∈ closure {y | y ∈ A ∧ S.subgroupRingAut ⊤ y}
def PolynomialMonicCondition : Prop := MatrixCondition_27 fun {p _} S κ _ _ ρ => S.MvPolynomialTotalDegreeCondition ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.submoduleInProof_69 N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, matrixInProof_2 r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, matrixInProof_2 (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def MatrixLieCondition : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), matrixInProof_2 r (U - 1) → ∃ B U' : Matrix κ κ A, matrixInProof_2 (r * c) (B - 1) ∧ matrixInProof_2 (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def PrimeMatrixCondition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : SubringGenEvalCanData p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → matrixInProof_2 (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, matrixInProof_2 ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    matrixInProof_2 (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def MatrixSubmoduleCondition_9 : Prop := LieRingLieAlgebraCondition fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.MvPolynomialTotalDegreeCondition ρ → S.submoduleInProof_69 N ρ → (∀ g ∈ N, matrixInProof_2 ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.MatrixMatrixCondition_2 ρ Θ ∧ matrixInProof_2 C Θ
def MatrixConditionMatrixCondition : Prop := MatrixCondition_27 fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ carrierInProof,
  S.MatrixMatrixCondition_2 ρ Θ → S.MatrixMatrixCondition_2 ρ' carrierInProof → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = carrierInProof * S.up T
def MatrixConditionSubmoduleCondition_4 : Prop := MatrixCondition_27 fun S _ _ _ ρ => ∀ Θ g, S.submoduleInProof_69 ⊤ ρ → S.MatrixMatrixCondition_2 ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def UniformBoundsGeneralPosition : Prop := MatrixCondition_27 fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.MvPolynomialTotalDegreeCondition ρ → S.submoduleInProof_69 N ρ → S.MatrixMatrixCondition_2 ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' carrierInProof, S.MvPolynomialTotalDegreeCondition ρ' → S.submoduleInProof_69 N ρ' → S.MatrixMatrixCondition_2 ρ' carrierInProof → (∀ g ∈ N, matrixInProof_2 δ (ρ' g - ρ g)) → matrixInProof_2 ε (carrierInProof - Θ)
def PrimeMatrixCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : SubringGenEvalCanData p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.MatrixMatrixCondition_2 ρ Θ → S'.MatrixMatrixCondition_2 ρ' (Θ.map f)
def MatrixConditionDiagonalCondition : Prop := MatrixCondition_27 fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.MatrixMatrixCondition_2 ρ (diagonal fun i => (w i : S.Λ))
def IsCompactSpanBoundCondition : Prop := MatrixCondition_27 fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.MvPolynomialTotalDegreeCondition ρ → S.submoduleInProof_69 N ρ → S.MatrixMatrixCondition_2 ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def AddSubmonoidProjCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : SubringGenEvalCanData p) ζ, S.subalgebraPowerSeries ζ ⊤ → ∃ (S' : SubringGenEvalCanData p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.subalgebraPowerSeries (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : SubringGenEvalCanData p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open PadicPlaces (valuationSubringArithmeticAction mvPolynomialInProof_6 ApprSubringCondition PrimeOverCondition starStarMulEq MvPolynomialAevalCondition_7 subsemiringMvPolynomial evalEqFderivGt)
def SubmoduleFinrankCondition_2 : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : valuationSubringArithmeticAction, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : valuationSubringArithmeticAction, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure AlgebraicNumbersMatrixIntermediate (u : mvPolynomialInProof_6 p) (S : SubringGenEvalCanData p) (ι : ℂ ≃+* S.Λ) (k : S.G →* valuationSubringArithmeticAction) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  overSpec : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, ApprSubringCondition (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  idealMembership_2 : (∀ N ∈ S.𝒪, ∃ b, u.IsAlgebraicSubringCondition b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.IsAlgebraicSubringCondition b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def FiniteDimensionalFinrankCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p), (∀ σ : valuationSubringArithmeticAction, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, ApprSubringCondition σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def ContainsSpecialLinearNcardCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p), 2 < p → ∃ S ι k ζ A, AlgebraicNumbersMatrixIntermediate u S ι k ∧ S.subalgebraPowerSeries ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def RangeGenCondition : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : mvPolynomialInProof_6 p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def SubmoduleMatrixCondition : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def subgroupInProof_15 : Set valuationSubringArithmeticAction := {σ | σ ∈ starStarMulEq e ∧ ∀ j, σ (t j) = t j}
def PrimeMvPolynomialCondition_3 (Q : ∀ {p : ℕ} [Fact p.Prime] (u : mvPolynomialInProof_6 p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p) e t O, 2 < p → PadicPlaces.MetricBallCondition u e O → SubmoduleMatrixCondition u e t → Q u e t O
def ValuationSubringMvPolynomial_2 : Prop := PrimeMvPolynomialCondition_3 fun u e t _ => ∃ u' s, MvPolynomialAevalCondition_7 u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def IsDomainIsDiscreteValuationRing_3 : Prop := PrimeMvPolynomialCondition_3 fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def PtsTailGtCondition : Prop := PrimeMvPolynomialCondition_3 fun {p _} u e t O => ∀ u' s x (m : ℕ), MvPolynomialAevalCondition_7 u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ subgroupInProof_15 u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def CardAlgOfSizeCondition : Prop := PrimeMvPolynomialCondition_3 fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ subgroupInProof_15 u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ subgroupInProof_15 u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def PolynomialNatDegreeCondition : Prop := PrimeMvPolynomialCondition_3 fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), MvPolynomialAevalCondition_7 u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ subgroupInProof_15 u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ subgroupInProof_15 u e t, ApprSubringCondition (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ subgroupInProof_15 u e t, ApprSubringCondition (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def ValuationSubringIdealCondition {n : ℕ} (ρ : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) : Prop := subsemiringMvPolynomial (starStarMulEq e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ starStarMulEq e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def UniformCmpCondition : Prop := PrimeMvPolynomialCondition_3 fun {p _} u e _ O => ∀ n (ρ : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) (ε : ℝ), ValuationSubringIdealCondition u e ρ → 0 < ε → ∀ h ∈ starStarMulEq e, ¬ matrixInProof_2 ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ starStarMulEq e, matrixInProof_2 ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def CompleteSpaceRangeCondition : Prop := PrimeMvPolynomialCondition_3 fun {p _} u e t O => ∀ n (ρ : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) u' s, ValuationSubringIdealCondition u e ρ → MvPolynomialAevalCondition_7 u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : SubringGenEvalCanData p) (k : S.G →* valuationSubringArithmeticAction), (∃ ζ A, S.subalgebraPowerSeries ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = subgroupInProof_15 u e t ∧ (S.MvPolynomialTotalDegreeCondition fun g => evalEqFderivGt (ρ (k g))) ∧
    ∀ (u₀ : mvPolynomialInProof_6 p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), AlgebraicNumbersMatrixIntermediate u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def KerConditionCondition_2 : Prop := PrimeMatrixCondition_15 → KerCondition
def KerConditionCondition_3 : Prop := KerCondition → PolynomialMonicCondition → MatrixLieCondition → PrimeMatrixCondition_15 → MatrixSubmoduleCondition_9
def KerConditionCondition : Prop := KerCondition → MatrixConditionMatrixCondition
def CompleteSpaceCondition_3 : Prop := MatrixConditionMatrixCondition → MatrixConditionSubmoduleCondition_4
def CanonicalHeightsBaseCondition : Prop := MatrixSubmoduleCondition_9 → MatrixConditionMatrixCondition → UniformBoundsGeneralPosition
def MeasureNNRealCondition : Prop := MatrixSubmoduleCondition_9 → MatrixConditionMatrixCondition → IsCompactSpanBoundCondition
def CompleteSpaceCondition_2 : Prop := SubmoduleFinrankCondition_2 → FiniteDimensionalFinrankCondition → ContainsSpecialLinearNcardCondition
def CompleteSpaceCondition_4 : Prop := FiniteDimensionalFinrankCondition → IsDomainIsDiscreteValuationRing_3
def CompleteSpaceCondition : Prop := IsDomainIsDiscreteValuationRing_3 → RangeGenCondition → PtsTailGtCondition
def CardConditionSubmonoidEndCondition_3 : Prop := SubmoduleFinrankCondition_2 → FiniteDimensionalFinrankCondition → IsDomainIsDiscreteValuationRing_3 → PolynomialNatDegreeCondition
def SubmoduleConditionCondition_48 : Prop := AddSubmonoidProjCondition → FiniteDimensionalFinrankCondition → RangeGenCondition → IsDomainIsDiscreteValuationRing_3 → PtsTailGtCondition → CardAlgOfSizeCondition → PolynomialNatDegreeCondition → UniformCmpCondition → CompleteSpaceRangeCondition
def SubmoduleConditionCondition_49 : Prop := MatrixSubmoduleCondition_9 → MatrixConditionMatrixCondition → MatrixConditionSubmoduleCondition_4 → UniformBoundsGeneralPosition → PrimeMatrixCondition → MatrixConditionDiagonalCondition → IsCompactSpanBoundCondition → FiniteDimensionalFinrankCondition → ContainsSpecialLinearNcardCondition → ValuationSubringMvPolynomial_2 → CompleteSpaceRangeCondition → PadicPlaces.PrimeMvPolynomialCondition_10
def SubmoduleConditionCondition_51 : Prop := SubmoduleCondition_28 → FiniteDimensionalFinrankCondition → ContainsSpecialLinearNcardCondition → PadicPlaces.PrimeMvPolynomialCondition_5
end PureShimura.SenOperators
