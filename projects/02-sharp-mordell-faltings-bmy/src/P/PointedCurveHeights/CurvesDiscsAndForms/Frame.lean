import P.MilnorWoodMethod.NormalCrossingCharts.RootMultiplicityBall
import P.MilnorWoodMethod.NormalCrossingCharts.TopologicalSpaceTowerConstants2
import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open Order TranspositionSystems Complex

def ArithmeticCondition_116 {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def OpensDifferentiableAtToMulData {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, ArithmeticCondition_116 K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def TopologicalSpaceContinuousCondition : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), ArithmeticConeCondition K →
  (∀ x : ℝ → B, Continuous x → (∃! g, OpensDifferentiableAtToMulData K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → OpensDifferentiableAtToMulData K x g →
    ∀ n : ℤ, OpensDifferentiableAtToMulData K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → OpensDifferentiableAtToMulData K (fun θ => x (θ, 0)) g →
    OpensDifferentiableAtToMulData K (fun θ => x (0, θ)) g' → Commute g g' ∧ OpensDifferentiableAtToMulData K (fun θ => x (θ, θ)) (g' * g)

abbrev SubmoduleColIdentityCondition (d : ℕ) : Type := {b : Fin d → ℂ // (orderEqLeadingCoeff b).Separable}

structure LamCountableCondition (d : ℕ) where
  y : SubmoduleColIdentityCondition d → Fin d → ℂ
  π : SubmoduleColIdentityCondition d → SubmoduleColIdentityCondition d → Perm (Fin d)
  K : SubmoduleColIdentityCondition d → SubmoduleColIdentityCondition d → MulAut (Order.DualNumberInProof d)
  prod : ∀ b, orderEqLeadingCoeff b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  isOpenMemTarget : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : ArithmeticConeCondition K
  lift : ∀ b b', RedAlgebraMapMapAlgebraMapOnFunData (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (cardLeAdd P) = cardLeAdd (P.map (π b b').toEmbedding)

def RealCondition : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.DualNumberInProof d), (∀ π, RedAlgebraMapMapAlgebraMapOnFunData π (lift π)) ∧
  (∀ π π', ArithmeticOrderCondition π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (cardLeAdd P) = cardLeAdd (P.map π.toEmbedding)

def MonicNatDegreeCondition : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (orderEqLeadingCoeff b).Monic ∧ (orderEqLeadingCoeff b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, orderEqLeadingCoeff (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', orderEqLeadingCoeff b' = orderEqLeadingCoeff b → b' = b) ∧ ∀ y : Fin d → ℂ, orderEqLeadingCoeff b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, orderEqLeadingCoeff b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def ArithmeticCondition_133 : Prop := ∀ d : ℕ, Nonempty (LamCountableCondition d)

def PrimeSubfieldCondition : Prop := ∀ (d : ℕ) (R : LamCountableCondition d) (x : ℝ → SubmoduleColIdentityCondition d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → OpensDifferentiableAtToMulData R.K x g → g (cardLeAdd .univ) = cardLeAdd .univ ∧
    g (cardLeAdd {i | (R.y (x 0) i).re < a}) = cardLeAdd {i | (R.y (x 0) i).re < a}

def ColContinuousCondition : Prop := ∀ (d : ℕ) (R : LamCountableCondition d) (x : ℝ → SubmoduleColIdentityCondition d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, orderEqLeadingCoeff (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → OpensDifferentiableAtToMulData R.K x g → GenColCondition col m g

def AnalyticAtSeparableCondition : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (orderEqLeadingCoeff (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), orderEqLeadingCoeff (b (s ^ N)) = ∏ i, (X - C (y s i))

def AnalyticAtInjectiveCondition_3 : Prop := ∀ (d : ℕ) (R : LamCountableCondition d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → SubmoduleColIdentityCondition d) g,
    (∀ θ, orderEqLeadingCoeff (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → OpensDifferentiableAtToMulData R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.DualNumberInProof d)) (l : List (MulAut (Order.DualNumberInProof d))), g = l.prod * φ ∧ Monotone col ∧
        GenColCondition col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ GenColCondition col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def CoeffEvalCondition (u : ComputableIrreducibleCondition k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def IntegralIdentityLogCondition (u : ComputableIrreducibleCondition k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, CoeffEvalCondition u a t ∧ CoeffEvalCondition u b t) ∧ ∀ x ∈ Icc a b, CoeffEvalCondition u x h

def TopBotFinrankBoundBotData : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : ComputableIrreducibleCondition k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : ComputableIrreducibleCondition k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.CardConnectedComponentsCondition β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.aevalEqAlgebraMap O) → DifferentiableOn ℂ Y O

def ContinuousContinuousOnCondition : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : ComputableIrreducibleCondition k d → ℝ) (W : ComputableIrreducibleCondition k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → ComputableIrreducibleCondition k d × ℝ × ℝ → ℂ
  M : ComputableIrreducibleCondition k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, CoeffEvalCondition u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, CoeffEvalCondition w.1 w.2 t
  cross : ∀ u a b h j, IntegralIdentityLogCondition u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, IntegralIdentityLogCondition u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, IntegralIdentityLogCondition u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def FrameCondition_3 : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def FrameIccCondition : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : ComputableIrreducibleCondition k d) (a b h : ℝ), 0 < k → IntegralIdentityLogCondition u a b h →
  (∀ c, IntegralIdentityLogCondition u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', CoeffEvalCondition u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, IntegralIdentityLogCondition u' a b h ∧ S.M u' a b h = S.M u a b h

def FrameIooCondition : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : ComputableIrreducibleCondition k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t) →
  u.CardConnectedComponentsCondition β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def FrameIooCondition_2 : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : ComputableIrreducibleCondition k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → IntegralIdentityLogCondition u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.aevalEqAlgebraMap {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.aevalEqAlgebraMap univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, CoeffEvalCondition u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def ScaleAlgebraMapCondition : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × ComputableIrreducibleCondition k d => ComputableIrreducibleCondition.evalIff w.1 w.2) univ ∧
  ∀ (u : ComputableIrreducibleCondition k d) (κ : ℂ), ComputableIrreducibleCondition.evalIff 1 u = u ∧ (∀ κ', ComputableIrreducibleCondition.evalIff (κ' * κ) u = ComputableIrreducibleCondition.evalIff κ' (ComputableIrreducibleCondition.evalIff κ u)) ∧
    (∀ y : Fin d → ℂ, orderEqLeadingCoeff u.2 = ∏ i, (X - C (y i)) → orderEqLeadingCoeff (ComputableIrreducibleCondition.evalIff κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((ComputableIrreducibleCondition.evalIff κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((ComputableIrreducibleCondition.evalIff κ u).SubMatrixLowRelEqCases ↔ u.SubMatrixLowRelEqCases) ∧ ((ComputableIrreducibleCondition.evalIff κ u).ValuationCondition ↔ u.ValuationCondition)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → ComputableIrreducibleCondition k d, ComputableIrreducibleCondition.TopologicalSpaceCondition (fun s => ComputableIrreducibleCondition.evalIff κ (v s)) → ComputableIrreducibleCondition.TopologicalSpaceCondition v)

end Arithmetic.MilnorWood.RootMonodromy
