module
public import P.EffectiveVojtaInequality.IteratedDerivatives.Place
public import P.DiophantineApplications.AbcStatementSettings.Choice

@[expose] public section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure ProjectiveVarietiesCondition_2 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  matrixNeZero_3 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace ProjectiveVarietiesCondition_2
variable (g : ProjectiveVarietiesCondition_2 K n)
def heightImpl (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def integralIdentity : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def eNNRealLeMetric : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def BoundedDegreeImpl (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.eNNRealLeMetric ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : ProjectiveVarietiesCondition_2 K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : ProjectiveVarietiesCondition_2 K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def NumberFieldFinrankCondition_319 (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : ProjectiveVarietiesCondition_2 K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.BoundedDegreeImpl κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.heightImpl (x a) ≤ b
end ProjectiveVarietiesCondition_2

def NumberFieldHeightCondition_11 : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : ProjectiveVarietiesCondition_2 K n),
  ∃ x ≠ 0, g.heightImpl x ≤ g.integralIdentity / n + g.eNNRealLeMetric + log |(discr K : ℝ)| + 2
def NumberFieldOverCondition_9 : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : ProjectiveVarietiesCondition_2 K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.integralIdentity = g.integralIdentity ∧
    (∀ x, x ≠ 0 → g'.heightImpl (ι ∘ x) = g.heightImpl x) ∧
    ∀ κ, g.BoundedDegreeImpl κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.BoundedDegreeImpl κ
def NumberFieldHeightCondition_14 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : ProjectiveVarietiesCondition_2 K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.heightImpl (c • x) = g.heightImpl x) ∧
  (∀ κ x, g.BoundedDegreeImpl κ → x ≠ 0 → |g.heightImpl x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.integralIdentity ≤ ∑ a, g.heightImpl (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.integralIdentity = -g.integralIdentity ∧ ∀ κ, g.BoundedDegreeImpl κ → g'.BoundedDegreeImpl κ
def NumberFieldDualCondition_2 : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : ProjectiveVarietiesCondition_2 K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.BoundedDegreeImpl κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : ProjectiveVarietiesCondition_2 K n, e.BoundedDegreeImpl (C * κ) ∧ e.integralIdentity = g.integralIdentity + g'.heightImpl l ∧
      ∀ T κ' b, κ ≤ κ' → e.NumberFieldFinrankCondition_319 1 T κ' b → g.NumberFieldFinrankCondition_319 1 T (C * κ') (b + C)
def NumberFieldFinrankCondition_329 (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : ProjectiveVarietiesCondition_2 K n), finrank ℚ K ≤ d → g.BoundedDegreeImpl (C * J) →
    g.NumberFieldFinrankCondition_319 1 T (C' * J) (g.integralIdentity / n + δ * J)
def NumberFieldBoundedDegreeCondition : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : ProjectiveVarietiesCondition_2 K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.BoundedDegreeImpl κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : ProjectiveVarietiesCondition_2 K n, e.BoundedDegreeImpl (C * κ) ∧ e.integralIdentity = g.integralIdentity - ∑ a, g.heightImpl (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.NumberFieldFinrankCondition_319 1 T κ' b → g.NumberFieldFinrankCondition_319 n T κ' (∑ a, g.heightImpl (x a) + b + C)
def NumberFieldFinrankCondition_303 : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : ProjectiveVarietiesCondition_2 K n), finrank ℚ K ≤ d → g.BoundedDegreeImpl (C * J) →
    g.NumberFieldFinrankCondition_319 n T (C' * J) (g.integralIdentity + δ * J)
def logSize_4 {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def NumberFieldInfinitePlaceCondition_38 : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    logSize_4 y (Fin.append (Fin.append P Q) R) + logSize_4 y P ≤
      logSize_4 y (Fin.append P Q) + logSize_4 y (Fin.append P R) + C

def AppendCondition_3 : Prop := NumberFieldHeightCondition_11 → NumberFieldOverCondition_9 → NumberFieldHeightCondition_14 → NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_15 → NumberFieldFinrankCondition_329 2
def AppendCondition : Prop := NumberFieldOverCondition_9 → NumberFieldHeightCondition_14 → NumberFieldDualCondition_2 → NumberFieldFinrankCondition_329 2 → ∀ n, 0 < n → NumberFieldFinrankCondition_329 n
def AppendCondition_4 : Prop := NumberFieldOverCondition_9 → NumberFieldHeightCondition_14 → NumberFieldBoundedDegreeCondition → (∀ n, 0 < n → NumberFieldFinrankCondition_329 n) → NumberFieldFinrankCondition_303
def LabConvexHullCondition : Prop := NumberFieldOverCondition_9 → NumberFieldHeightCondition_14 → NumberFieldFinrankCondition_303 → NumberFieldInfinitePlaceCondition_38 → PlaceSubmoduleCondition

end Arithmetic.AdditivePointCondition_2
