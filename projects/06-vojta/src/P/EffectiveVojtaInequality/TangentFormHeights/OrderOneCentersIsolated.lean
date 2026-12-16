import P.BombieriLangHeights.ExplicitHeights.AllDegreesForm

namespace Arithmetic.TangentFormHeights

def matrixEqFinitePlace (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def mvPolynomialInProof_105 (e : ℕ → ℕ) (n j : ℕ) : ℕ := (matrixEqFinitePlace e)^[j] n
def rangeSup_4 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun j => B (mvPolynomialInProof_105 e n j) d
def factorialMvPolynomial (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def factorialMvPolynomial_2 (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def factorialInProof_4 (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def factorialMvPolynomial_4 (q m : ℕ) : ℕ := (factorialInProof_4 q m + 1) ^ (2 * q)
def valuationIdentity_5 (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * factorialMvPolynomial (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) (factorialMvPolynomial_2 n)) + factorialMvPolynomial_2 n + 1 + 8 * (n + 1) ^ 3 +
    factorialMvPolynomial_4 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := rangeSup_4 e B (factorialMvPolynomial_2 n) d

end Arithmetic.TangentFormHeights

noncomputable section
namespace Arithmetic.TangentFormHeights
open NumberField Height MvPolynomial Module IsWeightedHomogeneousLogHeightTheory

open Classical in
def matrixInProof_80 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t, if I t ∈ Λ then x (J t) / x (I t) else 1

def MvPolynomialCardCondition_21 (rangeMemNonunits : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L] [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), rangeMemNonunits ∨ Λ = ∅ → Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, MatrixDerivationCondition β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatrixDerivationCondition (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
          matrixInProof_80 Λ x v p.1.1 p.1.2) ≤
          ∑ s, logHeightInProof β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, logHeightInProof β x b + finitePlaceLog β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def UnivCondition_4 : Prop := ∀ e C, MvPolynomialCardCondition_3 e C → MvPolynomialCardCondition_21 False Set.univ e C C

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

structure MvPolynomialSmallAevalIsLeftData (β : τ → Bool) (x : τ → F) (n : ℕ) where
  D : Finset τ
  R : τ → MvPolynomial τ ℤ
  small : ∀ l ∈ D, MatrixDerivationCondition β n (R l)
  zero : ∀ l ∈ D, aeval x (R l) = 0
  jacobian : (Matrix.of fun i j : D => aeval x (pderiv j.1 (R i.1))).det ≠ 0
  base : ∀ l ∈ D, β l = true → ∀ l' ∈ (R l).vars, β l' = true

def MvPolynomialSmallAevalIsLeftData.Dual {β : τ → Bool} {x : τ → F} {n : ℕ} (S : MvPolynomialSmallAevalIsLeftData β x n) (v : τ → τ → F) : Prop :=
  ∀ s ∉ S.D, (∀ t ∉ S.D, v s t = if s = t then 1 else 0) ∧ ∀ i ∈ S.D, ∑ l, v s l * aeval x (pderiv l (S.R i)) = 0
end State

def DualCondition_2 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : MvPolynomialSmallAevalIsLeftData β x n), ∃ v, S.Dual v

def DualUnivCondition : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n : ℕ)
  (S : MvPolynomialSmallAevalIsLeftData β x n) (v : τ → τ → F), S.Dual v → (∀ s ∉ S.D, β s = false → ∀ l, β l = true → v s l = 0) ∧
    ∀ l, β l = false → x l = ∑ s ∈ Finset.univ.filter (fun s => s ∉ S.D ∧ β s = false), x s * v s l

def MvPolynomialDualCondition : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (n n' : ℕ)
  (S : MvPolynomialSmallAevalIsLeftData β x n) (v : τ → τ → F) (H : MvPolynomial τ ℤ) (s : τ), S.Dual v → n ≤ n' → MatrixDerivationCondition β n' H → aeval x H = 0 →
    s ∉ S.D → ∑ l, v s l * aeval x (pderiv l H) ≠ 0 → (β s = true → ∀ l ∈ H.vars, β l = true) →
    ∃ S' : MvPolynomialSmallAevalIsLeftData β x n', S'.D = insert s S.D

def CharZeroMvPolynomialCondition_27 : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool) (x : τ → F)
  (e : ℕ) (H : MvPolynomial τ ℤ), H ≠ 0 → MatrixDerivationCondition β e H → aeval x H = 0 →
    ∃ (H' : MvPolynomial τ ℤ) (s : τ), s ∈ H.vars ∧ H'.vars ⊆ H.vars ∧ MatrixDerivationCondition β ((e + 1) ^ (e + 1)) H' ∧ aeval x H' = 0 ∧
      aeval x (pderiv s H') ≠ 0 ∧ (β s = true → ∀ l ∈ H'.vars, β l = true)

def NumberFieldDualCondition : Prop := ∀ rangeMemNonunits 𝒟 e B C, MvPolynomialCardCondition_21 rangeMemNonunits 𝒟 e B C →
  ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [NumberField F] (β : τ → Bool) (x : τ → F) (n : ℕ)
    (S : MvPolynomialSmallAevalIsLeftData β x n) (v : τ → τ → F) (Λ : Set τ), S.Dual v → rangeMemNonunits ∨ Λ = ∅ → Fintype.card τ ≤ n → finrank ℚ F ∈ 𝒟 →
    (∀ l ∈ Λ, x l ≠ 0) →
    (∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ MatrixDerivationCondition β (e n) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0) ∨
      logHeight (fun p : {p : ({s // s ∉ S.D} → τ) × ({s // s ∉ S.D} → τ) //
          β ∘ p.1 = β ∘ Subtype.val ∧ β ∘ p.2 = β ∘ Subtype.val} => matrixInProof_80 Λ x (fun s => v s.1) p.1.1 p.1.2) ≤
        ∑ s : {s // s ∉ S.D}, logHeightInProof β x (β s.1) + (1 / (n + 1) : ℝ) * ∑ b, logHeightInProof β x b + finitePlaceLog β Λ x +
          B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def logHeightMatrix {τ F : Type} [Field F] [NumberField F] {q : ℕ} (Λ : Set τ) (z : τ → F) (y : Fin q → τ → F) : ℝ :=
  logHeight fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) => matrixInProof_80 Λ z (Fin.cons z y) p.1 p.2

def NumberFieldIsLeftCondition : Prop := DualUnivCondition → ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  [Field F] [NumberField F] (c : κ → F) (z : τ → F) (n : ℕ) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n)
  (v : κ ⊕ τ → κ ⊕ τ → F) (Λ : Set τ), S.Dual v → z ≠ 0 →
    ∃ (q : ℕ) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}), z (s 0) ≠ 0 ∧
      LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) ∧
      logHeightMatrix Λ z (fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) ≤
        logHeight (fun p : {p : ({s // s ∉ S.D} → κ ⊕ τ) × ({s // s ∉ S.D} → κ ⊕ τ) //
          Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val} =>
            matrixInProof_80 (Sum.inr '' Λ) (Sum.elim c z) (fun s => v s.1) p.1.1 p.1.2)

def ArithmeticVariantsCondition_6 : Prop := ∀ (μ ν F : Type) [Fintype μ] [Fintype ν] [Field F] (M : Matrix μ ν F),
  Fintype.card μ < Fintype.card ν → ∃ (r : ℕ) (u : ν → F), r ≤ Fintype.card μ ∧ u ≠ 0 ∧ M.mulVec u = 0 ∧
    ∀ j, u j = 0 ∨ ∃ (a : Fin r → μ) (b : Fin r → ν), u j = (M.submatrix a b).det ∨ u j = -(M.submatrix a b).det

def MvPolynomialPolynomialCondition_5 : Prop := ∀ (ν F : Type) [Fintype ν] [DecidableEq ν] [Field F] (f : ν → MvPolynomial ν F)
  (g : MvPolynomial ν F) (x : ν → F) (P : MvPolynomial ν (Polynomial F)), P ≠ 0 → (∀ i, eval x (f i) = 0) →
    (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 → eval₂ (Polynomial.aeval g).toRingHom f P = 0 →
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval x g) = 0

def OrderOneCentersIsolated : Prop := ∀ (κ τ F : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F] [NumberField F]
  (c : κ → F) (z : τ → F) (n : ℕ) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (s : τ), Fintype.card (κ ⊕ τ) ≤ n → z s ≠ 0 →
    (∀ t, Sum.inr t ∈ S.D ↔ t ≠ s) → logHeight z ≤ factorialMvPolynomial n * (logHeight c + finrank ℚ F)
def OrderOneCentersIsolatedCondition : Prop := ArithmeticVariantsCondition_6 → MvPolynomialPolynomialCondition_5 → OrderOneCentersIsolated

def NumberFieldMvPolynomialCondition_101 (rangeMemNonunits : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (z : τ → F), finrank ℚ F ∈ 𝒟 → rangeMemNonunits ∨ Λ = ∅ → Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 →
    (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) → (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) →
      logHeight z ≤ factorialMvPolynomial (mvPolynomialInProof_105 e (factorialMvPolynomial_2 n) (factorialMvPolynomial_2 n)) * (coeffHeightImpl ρ + finrank ℚ F) ∨
      ∃ (q : ℕ) (y : Fin q → τ → F), 0 < q ∧ (∀ j, EqnCondition ρ z (y j)) ∧
        LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) ∧
        logHeightMatrix Λ z y ≤ (q + 1 + 1 / (n + 1) : ℝ) * logHeight z + (factorialMvPolynomial_2 n + 1) * coeffHeightImpl ρ +
          finitePlaceLog (fun _ => ()) Λ z + lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F)
def DualConditionOrderOneCenters : Prop := DualCondition_2 → DualUnivCondition → MvPolynomialDualCondition → CharZeroMvPolynomialCondition_27 → NumberFieldDualCondition → NumberFieldIsLeftCondition → OrderOneCentersIsolated →
  ∀ rangeMemNonunits 𝒟 e B C, MvPolynomialCardCondition_21 rangeMemNonunits 𝒟 e B C → NumberFieldMvPolynomialCondition_101 rangeMemNonunits 𝒟 e B C

def NumberFieldMvPolynomialCondition_3 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F),
  Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvPolynomialGlueEqnConditionTrueData ρ z →
    (∀ j, EqnCondition ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    (q + 1 + q * s.k / s.m : ℝ) * logHeight z ≤
      logHeightMatrix Λ z y + q / s.m * coeffHeightImpl s.σ + 8 * (n + 1) ^ 3 * finrank ℚ F

def InfiniteMvPolynomialCondition : Prop := ∀ (q m : ℕ) (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
  ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous (factorialInProof_4 q m) → g ∈ Ideal.span (Set.range f)
def NumberFieldMvPolynomialCondition_94 : Prop := ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (f : ι → MvPolynomial (Fin q) F),
  (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) → ∀ x : Fin q → F,
    m * logHeight x ≤ logHeight (fun a => eval x (f a)) + factorialMvPolynomial_4 q m * (coeffHeightImpl f + finrank ℚ F)
def NumberFieldMvPolynomialCondition_111 : Prop := InfiniteMvPolynomialCondition → NumberFieldMvPolynomialCondition_94
def NumberFieldMvPolynomialCondition_53 : Prop := ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
  (z : Fin 3 → F) (q : ℕ) (y : Fin q → Fin 3 → F), G.IsHomogeneous N → AlgebraicClosureAevalCondition Λ G → (∀ l ∈ Λ, z l ≠ 0) →
    eval z G = 0 → 0 < q → (∀ j, EqnCondition (fun _ : Unit => G) z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) → q = 1 ∧
      (N - 1 + Λ.card : ℝ) * logHeight z ≤ logHeightMatrix (Λ : Set (Fin 3)) z y +
        (factorialMvPolynomial_4 3 (N + 2) * (N + 1) : ℕ) * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F)
def ArithmeticCondition_159 : Prop := NumberFieldMvPolynomialCondition_94 → NumberFieldMvPolynomialCondition_53

def ValuationIdentityLiftCondition : Prop := NumberFieldMvPolynomialCondition_3 → NumberFieldMvPolynomialCondition_53 → ∀ rangeMemNonunits 𝒟 e B C, NumberFieldMvPolynomialCondition_101 rangeMemNonunits 𝒟 e B C →
  NumberFieldMvPolynomialCondition_20 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C) ∧ NumberFieldMvPolynomialCondition_18 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C)
def ComputableValuationIdentityCondition : Prop := ∀ e C, Computable e → Computable₂ C → Computable (valuationIdentity_5 e) ∧ Computable₂ (lift e C)

end Arithmetic.TangentFormHeights
