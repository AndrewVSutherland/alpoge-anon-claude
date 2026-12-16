import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixConditionCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.QuotientAddGroupSym

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory Height

def NumberFieldLogHeightCondition_3 (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure UniformlyEncardCondition (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  pNeEval : subringMvPolynomial Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = weierstrassPIdentity l
  exponent : ∀ l, map (k • weierstrassPIdentity l) = 0
  conjugate : ∀ σ : Γ, ∃ F, OpensDifferentiableAtToMulData Ω 1 F ∧ (∀ l, map l = 0 → algebraicIndependentEqZero 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (intermediateFieldInProof Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace UniformlyEncardCondition
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : UniformlyEncardCondition g k C Γ)

def AddSubmonoidModelCondition (F : V (Fin g) → ℂ) : Prop := OpensDifferentiableAtToMulData X.Ω 1 F ∧ ∀ l, X.map l = 0 → algebraicIndependentEqZero 1 (16 • l) F = F

def ComplexCondition_3 (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def evalIdentity_10 (b : toLexInProof (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if DetIdentityCondition X.map.ker ((16 : ℝ) • mvPolynomialEqAeval b) then algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof X.Ω) else 0

structure LowOrbitRangeActionData (M B : ℕ) (ω : ℂ) : Prop where
  low : NumberFieldLogHeightCondition_3 B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure IsAlgebraicLowActionData (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  isAlgebraicAdjoin : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → NumberFieldLogHeightCondition_3 B (F x)

structure IsThetaGenEvalIdentityActionData {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.AddSubmonoidModelCondition (ψ i)
  subsingletonElimInProof : ∀ σ i, X.ComplexCondition_3 σ (ψ i) (ψ i)
  genInProof : ∀ b, X.evalIdentity_10 b ∈ Submodule.span ℂ (Set.range ψ)

structure IdealMvPolynomialCutMoveData {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : AddSubgroupDifferentiableData f Λ
  mem_iff : ∀ a, mapsToIdentity X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (mapsToIdentity X.Ω a) = c • fun i => ψ i (16 • a)

end UniformlyEncardCondition

def actionInProof_2 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} (F : AlgebraicNumbersChartOpensComplex A e g)
    (X : UniformlyEncardCondition g k (Pt A (e.comp (algebraMap K AlgebraicNumbers))) (submoduleMatrix_2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ mapsToIdentity X.Ω a)) ∧
    ∀ σ P, (X.action σ P).xIdentity_2 = CategoryTheory.CategoryStruct.comp (specMapImpl (σ.1 : ℂ →+* ℂ)) P.xIdentity_2

variable (β : ℕ → ℕ)

def ElimCondition_2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {_ _ _ g} F =>
  ∃ X : UniformlyEncardCondition g (H n).factorial _ _, F.ChartMvPolynomialChartAtSourceData X

def ComputableEvalIdentityCondition : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : UniformlyEncardCondition g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.ChartMvPolynomialChartAtSourceData X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.LowOrbitRangeActionData M (H n t) ω ∧ ∀ b, X.IsAlgebraicLowActionData M (H n t) (c • X.evalIdentity_10 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x

end ExplicitAbelianVarieties
