import P.SiegelModularVarieties.ThetaSeriesAnalysis.ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrSubmodule endInProof_6)
variable {g : ℕ}

abbrev expSym (g : ℕ) := Fin g → ℂ
def ExpExpSymCondition (F : expSym g → ℂ) : Prop := ∃ C : ℝ, ∀ u : Fin g → ℝ, ‖F fun i => u i‖ ≤ C * Real.exp (C * ‖u‖)
def smImpl (Λ : ℕ) (a b : Fin g → ℝ) (F : expSym g → ℂ) (v : submoduleInProof_9 g) : ℂ :=
  ∑' n : Fin g → ℤ, let u : expSym g := fun j => a j + Λ * n j
    F u * ex (u ⬝ᵥ sym v *ᵥ u / 2 + u ⬝ᵥ fun j => (b j : ℂ))
def inrInl (M : ℕ) (c : toLexInProof g M) (F : expSym g → ℂ) (v : submoduleInProof_9 g) : ℂ :=
  ex ((∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / (2 * M ^ 2)) *
    smImpl 1 (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F v
def intermediateFieldInProof (M : ℕ) (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ) (F : expSym g → ℂ) (v : submoduleInProof_9 g) : ℂ :=
  smImpl (M / 2) (fun j => k j - (c (.inr j) % 2 : ℕ) / M) (fun j => (c (.inl j) % 2 : ℕ) / M) F v
structure ExpSymSmulAnalyticOnNhdSymData (μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) : Prop where
  add : ∀ F F', ExpExpSymCondition F → ExpExpSymCondition F' → ∀ v ∈ submoduleInProof_11 g, μ (F + F') v = μ F v + μ F' v
  smul : ∀ (z : ℂ) F v, μ (z • F) v = z * μ F v
  analyticAtGtPolynomial : ∀ F, ExpExpSymCondition F → AnalyticOnNhd ℂ (μ F) (submoduleInProof_11 g)
  matrixDim_3 : ∀ F, ExpExpSymCondition F → ∀ v ∈ submoduleInProof_11 g, ∀ Δ, fderiv ℂ (μ F) v Δ = Real.pi * I * μ (fun u => u ⬝ᵥ sym Δ *ᵥ u * F u) v
  gen : ∀ (w : expSym g) (k : ℕ), ∀ v ∈ submoduleInProof_11 g, ∀ x : ℂ, HasDerivAt (fun x => μ (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v)
    (μ (fun u => (u ⬝ᵥ w) ^ (k + 1) * exp (u ⬝ᵥ x • w)) v) x
def eeImpl (i : Option (Fin g)) : Fin g → ℤ := i.elim 0 fun i => Pi.single i 1
variable (M : ℕ)
def powerSeries (v : submoduleInProof_9 g) : ℂ := intermediateFieldInProof M 0 0 1 v
def intermediateFieldPowerSeries (v : submoduleInProof_9 g) : Pt g := of fun i j => intermediateFieldInProof M (eeImpl (some i)) 0 (fun u => u j) v / intermediateFieldInProof M (eeImpl (some i)) 0 1 v
def ofRealIdentity_4 (v : submoduleInProof_9 g) : Pt g := of fun i j => intermediateFieldInProof M 0 0 (fun u => u i * u j) v / powerSeries M v
def prodMemF (v : submoduleInProof_9 g) : Pt g := (intermediateFieldPowerSeries M v)⁻¹ᵀ * ofRealIdentity_4 M v * (intermediateFieldPowerSeries M v)⁻¹
def logLeNatAbs (k : Fin g → ℤ) (v : submoduleInProof_9 g) : ℂ :=
  log (intermediateFieldInProof M k 0 1 v / ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2)) / (2 * Real.pi * I)
def maxLeRange (v : submoduleInProof_9 g) : submoduleInProof_9 g := fun p => logLeNatAbs M (eeImpl (some p.1.1) + eeImpl (some p.1.2)) v - logLeNatAbs M (eeImpl (some p.1.1)) v -
  logLeNatAbs M (eeImpl (some p.1.2)) v + logLeNatAbs M 0 v
def subgroupEquiv (v : submoduleInProof_9 g) : matrixSymplecticGroup g ℂ := (fromBlocks 1 (sym v) 0 1 : matrixSymplecticGroup g ℂ) *
  (fromBlocks 1 0 ((2 * Real.pi * I : ℂ) • ofRealIdentity_4 M v) 1 : matrixSymplecticGroup g ℂ) *
  fromBlocks (intermediateFieldPowerSeries M v)⁻¹ 0 0 (intermediateFieldPowerSeries M v)ᵀ
def XXImpl (p : matrixInProof_34 g) (v : submoduleInProof_9 g) : submoduleInProof_9 g := isTranscendenceBasisEqTrdeg ((intermediateFieldPowerSeries M v)⁻¹ * sym (Pi.single p 1) * (intermediateFieldPowerSeries M v)⁻¹ᵀ)
def matrixInProof_32 (v : submoduleInProof_9 g) : Matrix (matrixInProof_34 g) (matrixInProof_34 g) ℂ := of fun p k => (XXImpl M p v + fderiv ℂ (maxLeRange M) v (XXImpl M p v)) k
def unitsEqMul (v : submoduleInProof_9 g) (i : Fin g) (u : expSym g) : ℂ := (u ᵥ* (intermediateFieldPowerSeries M v)⁻¹) i
abbrev inlInr_2 (g M : ℕ) := toLexInProof g M ⊕ toLexInProof g M × Fin g ⊕ (Option (Fin g) × Option (Fin g)) × toLexInProof g M
def primrecGtUnpair_2 : inlInr_2 g M → submoduleInProof_9 g → ℂ
  | .inl c => fun v => inrInl M c 1 v / powerSeries M v
  | .inr (.inl (c, i)) => fun v => inrInl M c (unitsEqMul M v i) v / powerSeries M v
  | .inr (.inr (k, c)) => fun v => powerSeries M v / intermediateFieldInProof M (eeImpl k.1 + eeImpl k.2) (fun i => c i) 1 v
def w2Impl (v : submoduleInProof_9 g) (i j : Fin g) (u : expSym g) : ℂ := unitsEqMul M v i u * unitsEqMul M v j u - prodMemF M v i j
def submoduleExpSym (v : submoduleInProof_9 g) (i j k : Fin g) (u : expSym g) : ℂ := unitsEqMul M v i u * unitsEqMul M v j u * unitsEqMul M v k u -
  (prodMemF M v i j * unitsEqMul M v k u + prodMemF M v i k * unitsEqMul M v j u + prodMemF M v j k * unitsEqMul M v i u)
def submoduleInProof_20 (v : submoduleInProof_9 g) (i j k l : Fin g) (u : expSym g) : ℂ := w2Impl M v i j u * w2Impl M v k l u -
  (prodMemF M v i k * w2Impl M v j l u + prodMemF M v i l * w2Impl M v j k u + prodMemF M v j k * w2Impl M v i l u + prodMemF M v j l * w2Impl M v i k u) -
  (prodMemF M v i k * prodMemF M v j l + prodMemF M v i l * prodMemF M v j k)
def submoduleInProof_23 (g M : ℕ) : Prop := iteratedTower 3 (g + 8) ≤ M ∧ 4 ∣ M

def ExpSymExpCondition : Prop := ∀ g, (∀ z : ℂ, ExpExpSymCondition fun _ : expSym g => z) ∧ (∀ w : expSym g, ExpExpSymCondition (fun u => u ⬝ᵥ w) ∧ ExpExpSymCondition fun u => exp (u ⬝ᵥ w)) ∧
  (∀ F F' : expSym g → ℂ, ExpExpSymCondition F → ExpExpSymCondition F' → ExpExpSymCondition (F + F') ∧ ExpExpSymCondition (F * F')) ∧ mvPowerSeries g ⊆ submoduleInProof_11 g ∧ IsOpen (mvPowerSeries g) ∧ Convex ℝ (mvPowerSeries g) ∧
  (∀ Λ (a b : Fin g → ℝ), 0 < Λ → ExpSymSmulAnalyticOnNhdSymData (smImpl Λ a b)) ∧ ∀ M (c : toLexInProof g M) (v : submoduleInProof_9 g), ExpSymSmulAnalyticOnNhdSymData (inrInl M c) ∧
    inrInl M c 1 v = spanBound M (sym v) c ∧ ∀ j, inrInl M c (fun u => u j) v = inrSubmodule (sym v) (fun i => ((c i : ℕ) : ℂ) / M) j
def IntermediateFieldInrInlCondition : Prop := ∀ g M (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ), 0 < M → 2 ∣ M → ∃ z : toLexInProof g M → ℂ,
  (∀ d, z d ≠ 0 → ∀ i, (d i : ℕ) % 2 = c i % 2) ∧ ∀ F, ExpExpSymCondition F → ∀ v ∈ submoduleInProof_11 g, intermediateFieldInProof M k c F v = ∑ d, z d * inrInl M d F v
def ez (z u : expSym g) : ℂ := exp (u ⬝ᵥ z)
def ExpSymInrInlCondition : Prop := ∀ g M (c : Fin 4 → toLexInProof g M), 0 < M → 2 ∣ M → (∀ i, 2 ∣ ∑ r, (c r i : ℕ)) → ∃ z : (Fin 4 → toLexInProof g M) → ℂ,
  ∀ v ∈ submoduleInProof_11 g, ∀ s t : expSym g, inrInl M (c 0) (ez s) v * inrInl M (c 1) (ez t) v * inrInl M (c 2) 1 v * inrInl M (c 3) 1 v =
    ∑ d, z d * (inrInl M (d 0) (ez ((1 / 2 : ℂ) • (s + t))) v * inrInl M (d 1) (ez ((1 / 2 : ℂ) • (s + t))) v *
      (inrInl M (d 2) (ez ((1 / 2 : ℂ) • (s - t))) v * inrInl M (d 3) (ez ((1 / 2 : ℂ) • (s - t))) v))
def TM : Prop := ∀ g (w w' : submoduleInProof_9 g → ℝ) (f f' : submoduleInProof_9 g → ℂ), (∀ z : ℂ, matrixInProof_24 (fun _ : submoduleInProof_9 g => ‖z‖) fun _ => z) ∧
  (∀ i j, matrixInProof_24 (fun v : submoduleInProof_9 g => 3 * nonnegativeInProof g ^ 2 * matrixInProof_43 v j j ^ 2) fun v => sym v i j) ∧ (matrixInProof_24 w f → ((∀ v ∈ mvPowerSeries g, w v ≤ w' v) → matrixInProof_24 w' f) ∧
    (Set.EqOn f f' (mvPowerSeries g) → matrixInProof_24 w f') ∧ (matrixInProof_24 w' f' → matrixInProof_24 (w + w') (f + f') ∧ matrixInProof_24 (2 * (w * w')) (f * f')) ∧
    ((∀ v ∈ mvPowerSeries g, w v ≤ 1 / 2) → matrixInProof_24 2 (fun v => (1 + f v)⁻¹) ∧ matrixInProof_24 (2 * w) fun v => log (1 + f v))) ∧
  ∀ D : submoduleInProof_9 g → Pt g, (∀ i j, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ)) fun v => D v i j) →
    (∀ v ∈ mvPowerSeries g, (1 + D v).det ≠ 0) ∧ ∀ i j, matrixInProof_24 2 fun v => (1 + D v)⁻¹ i j
def ProdSymCondition : Prop := ∀ g Λ (a b : Fin g → ℝ) (l : List (Fin g)), iteratedTower 2 (g + 8) ≤ Λ → (∀ j, |a j| ≤ 3) → l.length ≤ 2 →
  matrixInProof_24 (fun v => (l.map fun j => (matrixInProof_43 v j j ^ 2)⁻¹).prod / Λ) fun v => smImpl Λ a b (fun u => (l.map fun j => u j - a j).prod) v /
    ex ((fun j => (a j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) - if l = [] then 1 else 0
def SubmoduleNonnegativeCondition : Prop := ∀ g M, submoduleInProof_23 g M → (∀ p, matrixInProof_24 (fun _ => 1 / (nonnegativeInProof g : ℝ) ^ 4) fun v : submoduleInProof_9 g => maxLeRange M v p) ∧
  (∀ i j, matrixInProof_24 (fun _ => 4) fun v : submoduleInProof_9 g => (subgroupEquiv M v * (fromBlocks 1 (-sym (v + maxLeRange M v)) 0 1 : matrixSymplecticGroup g ℂ)) i j) ∧ ∀ v ∈ mvPowerSeries g,
    (∀ i j c, intermediateFieldInProof M (eeImpl i + eeImpl j) c 1 v ≠ 0) ∧ (intermediateFieldPowerSeries M v).det ≠ 0 ∧ (matrixInProof_32 M v).det ≠ 0 ∧
    (∀ p, ex (v p + maxLeRange M v p) = intermediateFieldInProof M (eeImpl (some p.1.1) + eeImpl (some p.1.2)) 0 1 v * powerSeries M v /
      (intermediateFieldInProof M (eeImpl (some p.1.1)) 0 1 v * intermediateFieldInProof M (eeImpl (some p.1.2)) 0 1 v))
def SubmoduleInrInlCondition_2 : Prop := ExpSymExpCondition → TM → ProdSymCondition → SubmoduleNonnegativeCondition
def SubmoduleInrInlCondition : Prop := ∀ g M, submoduleInProof_23 g M → ∀ (c : toLexInProof g M) i j k l, valuationSubringInProof (primrecGtUnpair_2 M) 90 (fun v => inrInl M c (w2Impl M v i j) v / powerSeries M v) ∧
  valuationSubringInProof (primrecGtUnpair_2 M) 90 (fun v => inrInl M c (submoduleExpSym M v i j k) v / powerSeries M v) ∧ valuationSubringInProof (primrecGtUnpair_2 M) 90 fun v => inrInl M c (submoduleInProof_20 M v i j k l) v / powerSeries M v
def SubmoduleAnalyticOnNhdCondition_3 : Prop := ExpSymExpCondition → IntermediateFieldInrInlCondition → ExpSymInrInlCondition → SubmoduleNonnegativeCondition → SubmoduleInrInlCondition
def SubmoduleAnalyticOnNhdCondition : Prop := ∀ g M, submoduleInProof_23 g M → (∀ a, AnalyticOnNhd ℂ (primrecGtUnpair_2 M a) (mvPowerSeries g)) ∧ ∀ p : matrixInProof_34 g,
  (∀ a, valuationSubringInProof (primrecGtUnpair_2 M) 200 fun v => fderiv ℂ (primrecGtUnpair_2 M a) v (XXImpl M p v)) ∧ (∀ k, valuationSubringInProof (primrecGtUnpair_2 M) 200 fun v => matrixInProof_32 M v p k) ∧
  ∃ Ω : submoduleInProof_9 g → matrixSymplecticGroup g ℂ, (∀ i j, valuationSubringInProof (primrecGtUnpair_2 M) 200 fun v => Ω v i j) ∧
    ∀ v ∈ mvPowerSeries g, ∀ i j, fderiv ℂ (fun u => subgroupEquiv M u i j) v (XXImpl M p v) = (subgroupEquiv M v * Ω v) i j
def ValuationConditionMvPolynomial_2 : Prop := ExpSymExpCondition → IntermediateFieldInrInlCondition → SubmoduleNonnegativeCondition → SubmoduleInrInlCondition → SubmoduleAnalyticOnNhdCondition
def ValuationConditionMvPolynomial_4 : Prop := ∀ g M b, ValuationCondition g M b → ∀ f f' : submoduleInProof_9 g → ℂ, valuationSubringInProof (primrecGtUnpair_2 M) b f → valuationSubringInProof (primrecGtUnpair_2 M) b f' → (∀ v ∈ mvPowerSeries g, f' v ≠ 0) →
  ∃ P : MvPolynomial (Option (matrixInProof_34 g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ E 1 b ∧
    ∀ v ∈ mvPowerSeries g, MvPolynomial.eval (fun o => o.elim (f v / f' v) fun p => ex (v p + maxLeRange M v p)) P = 0
def SymCondition_6 : Prop := ExpSymExpCondition → IntermediateFieldInrInlCondition → SubmoduleNonnegativeCondition → ValuationConditionMvPolynomial_4
def SymCondition_7 : Prop := ExpSymExpCondition → SubmoduleNonnegativeCondition → SubmoduleAnalyticOnNhdCondition → ValuationConditionMvPolynomial_4 → ValuationConditionSubmoduleCondition

end SiegelOptimalBounds.P
