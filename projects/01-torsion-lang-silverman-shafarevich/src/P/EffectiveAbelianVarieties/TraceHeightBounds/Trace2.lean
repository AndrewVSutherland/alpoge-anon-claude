import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldRingHomCondition
import P.EffectiveAbelianVarieties.TraceHeightBounds.Trace
import P.EffectiveAbelianVarieties.TraceHeightBounds.NegOneSmul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def traceInProof_3 (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure MatrixFormIsSectionFormData (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → toLexInProof (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, WittVectorMvPolynomialCondition M Ω (N ^ 2) (form s b)
  valueEqZero_91 : ∀ b a, form 1 b a = valuationIdentity_4 N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def MatrixFormIsSectionFormData.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : MatrixFormIsSectionFormData K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → toLexInProof (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure MatrixFormMatrixFormData (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (toLexInProof (Fin g) N) (Fin m) L
  factor : ℂ
  pNeEval : subringMvPolynomial Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, WittVectorMvPolynomialCondition (2 * k) Ω (N ^ 2) (form l)
  addSubgroupInProof_4 : ∀ j, IdealSpanCondition (i.comp (algebraMap K L)) (z j) (form · (j • a))
  mvPolynomialInProof_103 : ∀ x b, valuationIdentity_4 N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def factorialInProof_87 (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def sumInProof_9 (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  negOneSmul g N (1 + ((flatMapComputableGt ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end ExplicitAbelianVarieties
