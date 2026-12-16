import P.TranscendenceValuations.ErgodicHeights.IsLocallyFiniteMeasureStarProjection

set_option autoImplicit false
noncomputable section
def ErgodicHeights.logGtRec {I : Type} (i : I) (α : ℕ → I) : ℕ → I := fun n => Nat.casesOn n i α
namespace ErgodicHeights.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
def MeasurableSpaceStandardBorelSpace_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y Z I : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Countable I] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (x : Y → Z) (a : Z → I) (S : Z → Z) (p : I → ℝ)
  (A : Z → matrixSymplecticGroup ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → Measurable x → Measurable S → (∀ i, MeasurableSet {z | a z = i}) →
    Function.Injective (fun z => (a z, S z)) → (∀ᵐ y ∂P, x (T y) = S (x y)) →
    (∀ i D, MeasurableSet D → P.real {y | a (x y) = i ∧ x (T y) ∈ D} = p i * P.real (x ⁻¹' D)) → Summable (fun i => p i * Real.log (p i)) →
    Measurable A → CharZeroCondition P T 0 (A ∘ x) → IntegrableLogCondition_2 P (A ∘ x) → MeasurableInfDistCondition v → (∀ᵐ y ∂P, (v y).map (A (x y)).mulVecLin = v (T y)) →
    ∀ i (c : ℕ → ι → ℝ) (D : Set (Z × (ℕ → ℝ))), MeasurableSet D →
      P.real {y | a (x y) = i ∧ (x (T y), fun k => infDist (c k) (v (T y) : Set (ι → ℝ))) ∈ D} =
        p i * P.real {y | (x y, fun k => infDist (c k) (v y : Set (ι → ℝ))) ∈ D}

structure IntermediateFieldSubmoduleMatrixData (w : ι → ℝ) where
  Ξ : Type
  I : Type
  [measurableSpaceStandardBorelSpace : MeasurableSpace Ξ] [measurableSpaceStandardBorelSpace_2 : StandardBorelSpace Ξ] [iffIdealMemSpanSingleton : MeasurableSpace I] [spanBoundSubmodule : Countable I] [derivationAddSubmonoid : DiscreteMeasurableSpace I]
  τ : Measure Ξ
  p : Measure I
  [hPowEqMulAssoc_2 : IsProbabilityMeasure τ] [pp : IsProbabilityMeasure p]
  S : Ξ × I ≃ᵐ Ξ
  inv : MeasurePreserving S (τ.prod p) τ
  A : Ξ × I → matrixSymplecticGroup ι
  u : Ξ × I → matrixSymplecticGroup ι
  s : Ξ × (ℕ → I) → matrixSymplecticGroup ι
  measurableGtENNReal : Measurable A ∧ Measurable u ∧ Measurable s
  lo : (∀ z, matrixInProof_16 w (A z) ∧ idealMvPolynomial_2 w (u z - 1)) ∧ ∀ y, idealMvPolynomial_2 w (s y - 1)
attribute [instance] IntermediateFieldSubmoduleMatrixData.measurableSpaceStandardBorelSpace IntermediateFieldSubmoduleMatrixData.measurableSpaceStandardBorelSpace_2 IntermediateFieldSubmoduleMatrixData.iffIdealMemSpanSingleton IntermediateFieldSubmoduleMatrixData.spanBoundSubmodule IntermediateFieldSubmoduleMatrixData.derivationAddSubmonoid IntermediateFieldSubmoduleMatrixData.hPowEqMulAssoc_2 IntermediateFieldSubmoduleMatrixData.pp
variable {w : ι → ℝ} (L : IntermediateFieldSubmoduleMatrixData w)
abbrev IntermediateFieldSubmoduleMatrixData.Pt := L.Ξ × (ℕ → L.I)
def IntermediateFieldSubmoduleMatrixData.μ : Measure (ℕ → L.I) := Measure.infinitePi fun _ => L.p
def IntermediateFieldSubmoduleMatrixData.P : Measure L.Pt := L.τ.prod L.μ
def IntermediateFieldSubmoduleMatrixData.T (y : L.Pt) : L.Pt := (L.S (y.1, y.2 0), fun n => y.2 (n + 1))
def IntermediateFieldSubmoduleMatrixData.a (y : L.Pt) : matrixSymplecticGroup ι := L.A (y.1, y.2 0)
def IntermediateFieldSubmoduleMatrixData.Φ (z : L.Ξ × L.I) (g : matrixSymplecticGroup ι) : matrixSymplecticGroup ι := L.u z * L.A z * g * (L.A z)⁻¹
def IntermediateFieldSubmoduleMatrixData.InjOnSubmoduleCondition : Prop := CharZeroCondition L.P L.T w L.a ∧ (∀ᵐ y ∂L.P, L.s (L.T y) = L.Φ (y.1, y.2 0) (L.s y)) ∧
  ∃ G, (∀ᵐ y ∂L.P, y ∈ G) ∧ InjOn (fun y : L.Pt => (y.1, L.s y)) G
def IntermediateFieldSubmoduleMatrixData.ComplIsComplStepRevData (v : L.Pt → Submodule ℝ (matrixSymplecticGroup ι)) : Prop := MeasurableInfDistCondition v ∧ ∀ᵐ y ∂L.P, AlgImpl w (v y) ∧ v (L.T y) = cjImpl (L.a y) (v y)

def KernelIsMarkovKernelCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (π : L.Pt → ℝ) (c : Kernel (L.Ξ × ℝ) (ℕ → L.I))
  [IsMarkovKernel c] (G : Set L.Pt), L.InjOnSubmoduleCondition → Measurable π → (L.P.map fun y => (y.1, π y)).compProd c = L.P.map (fun y => ((y.1, π y), y.2)) →
    (∀ᵐ y ∂L.P, y ∈ G) → (∀ y ∈ G, ∀ y' ∈ G, y.1 = y'.1 → y.2 0 = y'.2 0 → (π y = π y' ↔ π (L.T y) = π (L.T y'))) →
    ∃ v : L.Ξ × ℝ → Submodule ℝ (matrixSymplecticGroup ι), MeasurableInfDistCondition v ∧ L.ComplIsComplStepRevData (fun y => v (y.1, π y)) ∧
      ∀ᵐ y ∂L.P, SubmoduleCondition_10 (v (y.1, π y)) ((c (y.1, π y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))

structure MetricSpaceCountablePolynomialDep where
  l : L.Ξ → Submodule ℝ (matrixSymplecticGroup ι)
  n : L.Ξ → Submodule ℝ (matrixSymplecticGroup ι)
  m : L.Ξ → Submodule ℝ (matrixSymplecticGroup ι)
  σ : Kernel L.Ξ (matrixSymplecticGroup ι)
  lam : Kernel L.Ξ (matrixSymplecticGroup ι)
  κ : Kernel (L.Ξ × matrixSymplecticGroup ι) (matrixSymplecticGroup ι)
  e : L.Ξ × L.I → NNReal
  sf : IsSFiniteKernel σ ∧ IsSFiniteKernel lam ∧ IsSFiniteKernel κ ∧ Measurable e
  lab : L.ComplIsComplStepRevData (l ·.1) ∧ L.ComplIsComplStepRevData (n ·.1) ∧ L.ComplIsComplStepRevData (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, L.p {z.2} • σ (L.S z) = (σ z.1).map (L.Φ z) ∧ 0 < e z ∧
    ∀ g, κ (L.S z, L.Φ z g) = e z • (κ (z.1, g)).map (L.Φ z)
  pt : ∀ᵐ y ∂L.P, L.μ.map (fun x => L.s (y.1, x)) ≤ σ y.1 ∧ (∃ O ∈ 𝓝 (L.s y), σ y.1 O = L.μ.map (fun x => L.s (y.1, x)) O) ∧
    SubmoduleCondition_10 (m y.1) ((σ y.1).map ((L.s y)⁻¹ * ·)) ∧ SubmoduleCondition_10 (l y.1) ((κ (y.1, L.s y)).map ((L.s y)⁻¹ * ·))
  finSuccEquivGtScalarColumnImage : ∀ᵐ ξ ∂L.τ, IsLocallyFiniteMeasure (lam ξ) ∧ (∀ X ∈ l ξ, (lam ξ).map (· * ex X) = lam ξ ∧ ∀ g, κ (ξ, g * ex X) = κ (ξ, g)) ∧
    (∀ g, ∀ᵐ g' ∂κ (ξ, g), idealMvPolynomial_2 w (g - 1) ∧ ∃ X ∈ l ξ, g' = g * ex X) ∧ (∀ᵐ g ∂lam ξ, κ (ξ, g) ≠ 0) ∧ (∀ R, ∃ C : NNReal, ∀ g, κ (ξ, g) (ball 0 R) ≤ C) ∧
    ∀ F φ, Measurable F → Measurable φ → ∫⁻ g, F g * avImpl (l ξ) φ g ∂σ ξ = ∫⁻ g, φ g * ∫⁻ g', F g' ∂κ (ξ, g) ∂lam ξ
variable {L}
def MetricSpaceCountablePolynomialDep.IsSaturatedIdealCondition (H : MetricSpaceCountablePolynomialDep L) : Prop := ∀ᵐ ξ ∂L.τ, ∀ X ∈ H.n ξ, (∀ t : ℝ, (H.lam ξ).map (· * ex (t • X)) = H.lam ξ) → X ∈ H.l ξ
def MetricSpaceCountablePolynomialDep.Over (K H : MetricSpaceCountablePolynomialDep L) : Prop := K.n = H.n ∧ K.m = H.m ∧ K.σ = H.σ ∧ K.lam = H.lam ∧
  ∀ᵐ ξ ∂L.τ, H.l ξ ≤ K.l ξ ∧ ∀ g, K.κ (ξ, g) = (measureInProof_14 (optionEquivLeftEqPolynomial (K.l ξ) (H.l ξ))).bind fun v => H.κ (ξ, g * ex v)
def HImageDisjointAckConditionCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (H : MetricSpaceCountablePolynomialDep L), L.InjOnSubmoduleCondition → ∃ K : MetricSpaceCountablePolynomialDep L, K.Over H ∧ K.IsSaturatedIdealCondition
def ElimReindexCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (K : MetricSpaceCountablePolynomialDep L), L.InjOnSubmoduleCondition → ∀ η > (0 : ENNReal),
  ∃ G, MeasurableSet G ∧ L.P Gᶜ ≤ η ∧ ∀ (ψ : matrixSymplecticGroup ι → ℝ) (R : ℝ), Continuous ψ → HasCompactSupport ψ → ∀ ε > (0 : ENNReal), ∃ c₀, ∀ c ≥ c₀,
    ∀ y ∈ G, L.T^[c] y ∈ G → ∫⁻ g in ball 0 R, ‖∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y * (castGtDistinct L.T L.a c y)⁻¹ * g * castGtDistinct L.T L.a c y) -
      ∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y)‖ₑ ∂(K.lam (L.T^[c] y).1).map ((L.s (L.T^[c] y))⁻¹ * ·) ≤ ε

structure Pair (K : MetricSpaceCountablePolynomialDep L) where
  Q : Measure (L.Pt × L.Pt)
  b : L.Pt → matrixSymplecticGroup ι
  D : L.Pt → NNReal
  Γ : L.Pt × L.Pt → matrixSymplecticGroup ι → matrixSymplecticGroup ι
  inv : Measure.QuasiMeasurePreserving (Prod.map L.T L.T) Q Q ∧ Q.map Prod.fst = L.P ∧ Q.map Prod.swap = Q
  measurableGtENNReal : Measurable b ∧ Measurable D ∧ ∀ y, matrixInProof_16 w (b y) ∧ 0 < D y
  hTendstoInMeasureGtAtTop : ∀ F : L.Pt → ℝ, Measurable F → TendstoInMeasure Q (fun n z => F (L.T^[n] z.1) - F (L.T^[n] z.2)) atTop 0
  statement_eq_proof_type : ∀ᵐ z ∂Q, z.1.2 = z.2.2 ∧ (b (L.T z.1))⁻¹ * L.a z.1 * b z.1 = (b (L.T z.2))⁻¹ * L.a z.2 * b z.2 ∧
    (∀ v ∈ [K.l, K.n, K.m], cjImpl (b z.1)⁻¹ (v z.1.1) = cjImpl (b z.2)⁻¹ (v z.2.1)) ∧
    K.e (z.1.1, z.1.2 0) * D (L.T z.1) / D z.1 = K.e (z.2.1, z.2.2 0) * D (L.T z.2) / D z.2
  gam : ∀ᵐ z ∂Q, let M := mulMembership (cjImpl (b z.1)⁻¹ (K.m z.1.1))
    AnalyticAt ℝ (Γ z) 1 ∧ (∀ g ∈ M, Tendsto (fun t => linearEquivDilatransvection w t * Γ z (linearEquivDilatransvection w (-t) * g * linearEquivDilatransvection w t) * linearEquivDilatransvection w (-t)) atTop (𝓝 g)) ∧
    (∀ᶠ g in 𝓝[M] 1, g⁻¹ * Γ z g ∈ mulMembership (cjImpl (b z.1)⁻¹ (K.n z.1.1)) ∧ Γ z.swap (Γ z g) = g) ∧
    ∃ O ∈ 𝓝 (1 : matrixSymplecticGroup ι), ∀ᵐ x ∂L.μ, (b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2 ∈ O →
      Γ z ((b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2) = (b z.1)⁻¹ * (L.s z.1)⁻¹ * L.s (z.1.1, x) * b z.1
def Pair.LeadInlCarrier {K : MetricSpaceCountablePolynomialDep L} (Z : Pair K) : Prop :=
  ∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[mulMembership (cjImpl (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ mulMembership (cjImpl (Z.b z.1)⁻¹ (K.l z.1.1))
def PairCondition_11 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (K : MetricSpaceCountablePolynomialDep L) (Z : Pair K), L.InjOnSubmoduleCondition → K.IsSaturatedIdealCondition → Z.LeadInlCarrier

def IooExpCondition : Prop := ∀ (J : Type) [Fintype J] (ρ j : J → ℝ) (i₀ : J), (∀ i, 0 < ρ i ∧ ρ i < j i) → ∃ c > (0 : ℝ), ∃ k : ℕ, ∀ ε ∈ Ioo 0 c,
  ∀ (N : J → ℕ → ℕ → ℝ) (C : ℕ → ℝ), (∀ n, 1 ≤ C n) → (∀ i a b, 0 ≤ N i a b) → 0 < N i₀ 0 0 →
    (∀ i (a b a' b' : ℕ), N i a' b' ≤ C a * C b * C a' * C b' *
      Real.exp (ρ i * (b' - b) - j i * (a' - a) + ε * (|(a' : ℝ) - a| + |(b' : ℝ) - b|)) * N i a b) →
    ∃ b : ℕ → ℕ, ∀ᶠ a : ℕ in atTop, (1 + c) * a ≤ b a ∧ ρ i₀ * b a ≤ 2 * j i₀ * a ∧ b a ≤ b (a + 1) ∧ b a < b (a + k) ∧
      (∀ i, c * N i a (b a) ≤ C a * C (b a)) ∧ ∃ i, 1 ≤ C a * C (b a) * N i a (b a)
def IsAlgClosedCharZeroCondition_4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (K : MetricSpaceCountablePolynomialDep L), L.InjOnSubmoduleCondition → K.IsSaturatedIdealCondition → ∀ᵐ y ∂L.P,
  ∀ ξ : matrixSymplecticGroup ι → matrixSymplecticGroup ι, (∀ i j, ExpSymCondition (ξ · i j)) → (∀ g ∈ mulMembership (K.m y.1), ξ g ∈ K.n y.1 ∧
      Tendsto (fun t => linearEquivDilatransvection w (-t) * ξ (linearEquivDilatransvection w t * g * linearEquivDilatransvection w (-t)) * linearEquivDilatransvection w t) atTop (𝓝 0)) →
    (∀ φ : matrixSymplecticGroup ι → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ g, fderiv ℝ φ g (g * ξ g) ∂(K.lam y.1).map ((L.s y)⁻¹ * ·) = 0) →
    ∀ g ∈ mulMembership (K.m y.1), ξ g ∈ K.l y.1
structure submoduleInProof_22 (L : IntermediateFieldSubmoduleMatrixData w) where
  l : L.Ξ → Submodule ℝ (matrixSymplecticGroup ι)
  n : L.Ξ → Submodule ℝ (matrixSymplecticGroup ι)
  m : L.Ξ → Submodule ℝ (matrixSymplecticGroup ι)
  t : Kernel (L.Ξ × matrixSymplecticGroup ι) (ℕ → L.I)
  e : L.I → NNReal
  PrimrecPrimrecRelCondition : Set (L.Ξ × matrixSymplecticGroup ι)
  O : L.Ξ → Set (matrixSymplecticGroup ι)
  r : L.Pt → NNReal
  sf : IsSFiniteKernel t ∧ MeasurableSet PrimrecPrimrecRelCondition ∧ Measurable r ∧ ∀ i, 0 < e i
  lab : L.ComplIsComplStepRevData (l ·.1) ∧ L.ComplIsComplStepRevData (n ·.1) ∧ L.ComplIsComplStepRevData (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, O (L.S z) ⊆ L.Φ z '' O z.1 ∧ (∀ᵐ x ∂L.μ, x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z)) ∧ ∀ g,
    ((L.S z, L.Φ z g) ∈ PrimrecPrimrecRelCondition ↔ (z.1, g) ∈ PrimrecPrimrecRelCondition) ∧ t (L.S z, L.Φ z g) = e z.2 • ((t (z.1, g)).restrict {x | x 0 = z.2}).map (fun x k => x (k + 1)) ∧
      ∀ᵐ x ∂t (z.1, g), (x 0 = z.2 → L.s (L.T (z.1, x)) = L.Φ z (L.s (z.1, x))) ∧ (x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z))
  cos : ∀ᵐ ξ ∂L.τ, ∀ g, t (ξ, g) univ < ⊤ ∧ (∀ X ∈ l ξ, t (ξ, g * ex X) = t (ξ, g) ∧ ((ξ, g) ∈ PrimrecPrimrecRelCondition → (ξ, g * ex X) ∈ PrimrecPrimrecRelCondition)) ∧
    ∀ᵐ x ∂t (ξ, g), (ξ, g) ∈ PrimrecPrimrecRelCondition ∧ ∃ X ∈ l ξ, L.s (ξ, x) = g * ex X
  sym : ∀ F : L.Pt × (ℕ → L.I) → ENNReal, Measurable F →
    ∫⁻ y, ∫⁻ x, F (y, x) ∂t (y.1, L.s y) ∂L.P = ∫⁻ y, ∫⁻ x, F ((y.1, x), y.2) ∂t (y.1, L.s y) ∂L.P
  pt : ∀ᵐ y ∂L.P, 0 < r y ∧ (y.1, L.s y) ∈ PrimrecPrimrecRelCondition ∧ ball (L.s y) (r y) ⊆ O y.1 ∧
    (∀ g ∈ ball (L.s y) (r y), (y.1, g) ∈ PrimrecPrimrecRelCondition → r y ≤ t (y.1, g) univ ∧ r y * t (y.1, g) {x | L.s (y.1, x) ∈ ball (L.s y) (r y)} ≤ 1) ∧
    SubmoduleCondition_10 (m y.1) (L.μ.map fun x => (L.s y)⁻¹ * L.s (y.1, x)) ∧ SubmoduleCondition_10 (l y.1) ((t (y.1, L.s y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))
def SubmoduleLamCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (Z : submoduleInProof_22 L), L.InjOnSubmoduleCondition → ∃ H : MetricSpaceCountablePolynomialDep L,
  H.l = Z.l ∧ H.n = Z.n ∧ H.m = Z.m ∧ (∀ z, H.e z = Z.e z.2) ∧ ∀ᵐ y ∂L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ Z.PrimrecPrimrecRelCondition) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (L.s y) (Z.r y)) = ((Z.t (y.1, g)).map fun x => L.s (y.1, x)).restrict (ball (L.s y) (Z.r y))
def MetricSpaceCountablePolynomialDep.subfieldInProof_3 (K : MetricSpaceCountablePolynomialDep L) (y₁ y₂ : L.Pt) : Prop := ∃ (c : Submodule ℝ (matrixSymplecticGroup ι)) (X Φ : matrixSymplecticGroup ι → matrixSymplecticGroup ι → matrixSymplecticGroup ι),
  c ⊓ K.l y₂.1 = ⊥ ∧ c ⊔ K.l y₂.1 = K.m y₂.1 ∧ (∀ v ∈ c, ∀ t, linearEquivDilatransvection w t * v * linearEquivDilatransvection w (-t) ∈ c) ∧
  (∀ i j, ∃ p : MvPolynomial (ι × ι ⊕ ι × ι) ℝ, ∀ h v, X h v i j = MvPolynomial.eval (Sum.elim (fun a => h a.1 a.2) fun a => v a.1 a.2) p) ∧
  (∀ v ∈ c, X 1 v = 0) ∧ (∃ h ∈ mulMembership (K.l y₁.1), ∃ v ∈ c, X h v ≠ 0) ∧
  (∀ h ∈ mulMembership (K.l y₁.1), Measurable (Φ h) ∧ ∀ v ∈ c, X h v ∈ c ∧ ex (-v) * ex (v + X h v) ∈ mulMembership (K.n y₂.1) ∧
    Tendsto (fun t => linearEquivDilatransvection w (-t) * X h (linearEquivDilatransvection w t * v * linearEquivDilatransvection w (-t)) * linearEquivDilatransvection w t) atTop (𝓝 0) ∧ ∀ k ∈ mulMembership (K.l y₂.1), Φ h (ex v * k) = ex (v + X h v) * k) ∧
  ∀ᵐ h ∂(K.κ (y₁.1, L.s y₁)).map ((L.s y₁)⁻¹ * ·),
    ((K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)).map (Φ h) = (K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)
def SubringCharZeroCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (K : MetricSpaceCountablePolynomialDep L) (Z : Pair K) (G : Set L.Pt), L.InjOnSubmoduleCondition → ¬ Z.LeadInlCarrier →
  (∀ᵐ y ∂L.P, y ∈ G) → ∃ y₁ ∈ G, ∃ y₂ ∈ G, K.subfieldInProof_3 y₁ y₂
def SubfieldAddSubgroupCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (K : MetricSpaceCountablePolynomialDep L), L.InjOnSubmoduleCondition → K.IsSaturatedIdealCondition →
  ∃ G : Set L.Pt, (∀ᵐ y ∂L.P, y ∈ G) ∧ ∀ y₁ ∈ G, ∀ y₂ ∈ G, ¬ K.subfieldInProof_3 y₁ y₂
theorem addSubgroupInProof_22 (a : SubringCharZeroCondition_2) (b : SubfieldAddSubgroupCondition) : PairCondition_11 := fun ι _ _ w L K Z hL hK => by
  by_contra hn
  obtain ⟨G, hG, h⟩ := b ι w L K hL hK
  obtain ⟨y₁, h₁, y₂, h₂, hl⟩ := a ι w L K Z G hL hn hG
  exact h y₁ h₁ y₂ h₂ hl

structure valuationSubringTotalDegree (H : MetricSpaceCountablePolynomialDep L) extends Pair H where
  powMembership : Measure ℝ
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : ℝ × (ℕ → L.I) × ℝ → L.Pt
  pa : L.Ξ → ℝ
  pr : IsProbabilityMeasure powMembership ∧ IsProbabilityMeasure ρ ∧ Measurable pa ∧ MeasurePreserving Θ (powMembership.prod ρ) L.P ∧
    Q = ((powMembership.prod powMembership).prod ρ).map fun z => (Θ (z.1.1, z.2), Θ (z.1.2, z.2))
  dep : (∀ᵐ z ∂powMembership.prod ρ, pa (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧ (∀ y, D y = 1) ∧
    ∀ ξ finiteIndexInProof x, pa ξ = pa finiteIndexInProof → L.s (ξ, x) = L.s (finiteIndexInProof, x) ∧ b (ξ, x) = b (finiteIndexInProof, x) ∧ H.m ξ = H.m finiteIndexInProof
  all : ∀ v, L.ComplIsComplStepRevData v → ∀ᵐ z ∂Q, cjImpl (b z.1)⁻¹ (v z.1) = cjImpl (b z.2)⁻¹ (v z.2)
def cardEqT {e : ℕ} (h : Submodule ℝ (matrixSymplecticGroup ι)) (X : Fin e × Bool → matrixSymplecticGroup ι) : ℝ := Matrix.det (Matrix.of fun i j =>
  inner ℝ ((h.comap euclideanSpace_2)ᗮ.starProjection (WithLp.toLp 2 fun a => X (i, true) a.1 a.2)) (WithLp.toLp 2 fun a => X (j, false) a.1 a.2))
def contDiffAtEqFderiv (l : Submodule ℝ (matrixSymplecticGroup ι)) (a : ι × ι) : matrixSymplecticGroup ι := continuousLinearMapProj l (Matrix.single a.1 a.2 1)
def SubmoduleExpCondition_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : IntermediateFieldSubmoduleMatrixData w) (H K : MetricSpaceCountablePolynomialDep L) (Z : valuationSubringTotalDegree H), L.InjOnSubmoduleCondition → K.Over H → K.IsSaturatedIdealCondition →
  (∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[mulMembership (cjImpl (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ mulMembership (cjImpl (Z.b z.1)⁻¹ (K.l z.1.1))) ∧
  ∃ (c : Kernel L.Ξ L.Ξ) (t : Kernel L.Pt (ℕ → L.I)) (m : L.Pt → ℝ), IsMarkovKernel c ∧ IsMarkovKernel t ∧ Measurable m ∧ (∀ y, 0 < m y) ∧
    (L.τ.compProd c).map Prod.swap = L.τ.compProd c ∧ (∀ᵐ ξ ∂L.τ, ∀ᵐ finiteIndexInProof ∂c ξ, Z.pa finiteIndexInProof = Z.pa ξ ∧ K.l finiteIndexInProof = K.l ξ ∧ c finiteIndexInProof = c ξ) ∧
    (L.P.compProd t).map (fun z => (z.1.1, z.2)) = L.P ∧ (∀ᵐ y ∂L.P, SubmoduleCondition_10 (K.l y.1) ((t y).map fun x => (L.s y)⁻¹ * L.s (y.1, x))) ∧
    ∀ᵐ z ∂Z.Q, ∃ O ∈ 𝓝 (L.s z.2), ∀ᵐ x ∂t z.2, L.s (z.2.1, x) ∈ O →
      let B := Z.b (z.1.1, x) * (Z.b (z.2.1, x))⁻¹ * Z.b z.2 * (Z.b z.1)⁻¹
      cjImpl B (K.l z.1.1) = K.l z.1.1 ∧ ∀ e, let ν := (c z.1.1).restrict {ξ | Module.finrank ℝ (K.l ξ) = Module.finrank ℝ (H.l ξ) + e}
        ν.map (fun ξ (a : Fin e × Bool → ι × ι) => cardEqT (H.l ξ) (fun i => continuousAtGt B (contDiffAtEqFderiv (K.l z.1.1) (a i))) / m (ξ, z.1.2) ^ 2) =
          ν.map fun ξ (a : Fin e × Bool → ι × ι) => cardEqT (H.l ξ) (fun i => contDiffAtEqFderiv (K.l z.1.1) (a i)) / m (ξ, z.1.2) ^ 2

end ErgodicHeights.G
