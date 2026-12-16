import P.ShafarevichVarieties.CompactComplexManifolds.Regular

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

variable {n : ℕ} {Z X : submonoidInProof_2 n}

def detLog (ψ : Z.M → X.M) (c : EtaleCoordinates n Z.M) (c' : EtaleCoordinates n X.M) : E n → E n := c' ∘ ψ ∘ c.symm
def matrixIdentity_110 (ψ : Z.M → X.M) (z : Z.M) : E n →L[ℝ] E n :=
  fderiv ℝ (detLog ψ (chartAt (E n) z) (chartAt (E n) (ψ z))) (chartAt (E n) z z)

def Pair (ψ : Z.M → X.M) (c : EtaleCoordinates n Z.M) (c' : EtaleCoordinates n X.M) (z : Z.M) : Prop :=
  SourceChartAtCondition c ∧ SourceChartAtCondition c' ∧ z ∈ c.source ∧ ψ z ∈ c'.source

def ArithmeticHeightTransferCondition (ψ : Z.M → X.M) (F : Z.M → ℂ) : Prop := Continuous ψ ∧ ∀ z, ∃ c c', Pair ψ c c' z ∧ AnalyticAtCondition_2 (detLog ψ c c') (c z) ∧
  AnalyticAtCondition_2 (fun y => (arithmeticEqMvPolynomial (toP c' (detLog ψ c c' y))).det * F (c.symm y)) (c z)

def SubringMulVecCondition (ψ : Z.M → X.M) (μ : Z.M → E n →L[ℝ] E n) (ν : X.M → E n →L[ℝ] E n) : Prop := ModelCondition_2 ν ∧ ∃ w : Z.M → E n, ∀ z,
  ∃ c c' W W', AbsoluteValueCastCondition μ c W z ∧ AbsoluteValueCastCondition ν c' W' (ψ z) ∧
    AnalyticAtCondition_2 (fun y => chartAtInProof c' (detLog ψ c c' y) (w (c.symm y)) - fderiv ℝ (detLog ψ c c') y (W y) + W' (detLog ψ c c' y)) (c z)

def NormedAddCommGroupNormedSpaceCond.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) (ψ : Z.M → X.M) (F : Z.M → ℂ)
    (a : Z.M → V →L[ℂ] V) (z : Z.M) : V := F z • G.Γ (matrixIdentity_110 ψ z) (a z G.top)

def NormedAddCommGroupNormedSpaceCond.powBoundInProof_222 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) (l : List (X.M → E n →L[ℝ] E n))
    (x : X.M) : V →L[ℂ] V := (l.map fun ν => G.flipCondition (ν x)).prod

def PosDefStarCondition : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G =>
  (∃ C, ∀ (g g' : FlipCondition n) (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → MatrixSingleCondition A → (∀ w, starInProof g' (A w) ≤ starInProof g w) →
    (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re) ∧
  ∀ (τ W w W' : E n → E n) (φ : E n → ℂ) (u : E n → V) (y : E n), AnalyticAtCondition_2 τ y → AnalyticAtCondition_2 φ y → ContDiffAt ℝ ∞ u (τ y) →
    G.linearEquivOfLinearMap u (τ y) = 0 → G.linearEquivOfLinearMap (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → AnalyticAtCondition_2 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.lieLeNorm (w z) (u (τ z)))) y ∧
        G.linearEquivOfLinearMap (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.lieLeNorm (w z) (u (τ z)))) y =
          G.flipCondition (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.flipCondition (fderiv ℝ W' (τ y)) (u (τ y))))

def SubmonoidConditionSubmonoidCondition : Prop := SubmonoidCondition_11 fun n V _ _ _ G Z => ∀ (X : submonoidInProof_2 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), ArithmeticHeightTransferCondition ψ F →
  PosTopCardEventuallyCurryIffData (n := n) (fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det) ∧ (∀ z, MatrixSingleCondition (matrixIdentity_110 ψ z)) ∧
  Continuous (fun z => ‖F z‖ ^ 2 / (X.g (ψ z)).det.re) ∧ ∀ c c' z, Pair ψ c c' z → AnalyticAtCondition_2 (detLog ψ c c') (c z) ∧
    AnalyticAtCondition_2 (fun y => (arithmeticEqMvPolynomial (toP c' (detLog ψ c c' y))).det * F (c.symm y)) (c z) ∧
    (∀ a : Z.M → V →L[ℂ] V, G.rep (G.over ψ F a) c (c z) = ((arithmeticEqMvPolynomial (toP c' (c' (ψ z)))).det * F z) •
      G.Γ (fderiv ℝ (detLog ψ c c') (c z)) ((G.Γ (toP c' (c' (ψ z))) * a z * G.Γ (chartAtInProof c' (c' (ψ z)))) G.top)) ∧
    ∀ l : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ l, ModelCondition_2 ν) → ∀ᶠ y in 𝓝 (c' (ψ z)),
      ContDiffAt ℝ ∞ (fun y => G.toPChartAt (G.powBoundInProof_222 l) c' y G.top) y ∧ G.linearEquivOfLinearMap (fun y => G.toPChartAt (G.powBoundInProof_222 l) c' y G.top) y = 0

def SubmonoidCompletionCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ G Z K => ∀ (X : submonoidInProof_2 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), ArithmeticHeightTransferCondition ψ F →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.OrthonormalCondition b →
    ∀ l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n)), (∀ q ∈ l, SubringMulVecCondition ψ q.1 q.2) →
      ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.powBoundInProof_222 (l.map Prod.snd) (ψ z)) ∧ K.P.grpOver s = 0 ∧
        co b s = (l.map fun q => matrixInProof_100 b (K.flipCondition q.1)).prod *ᵥ co b (K.top fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det)

def SubmonoidModelCondition_3 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∃ C : ℝ, ∀ (Z X : submonoidInProof_2 n) (K : ModelInProof G Z) (ψ : Z.M → X.M) (F : Z.M → ℂ),
  ArithmeticHeightTransferCondition ψ F → (∀ z w, starInProof (X.g (ψ z)) (matrixIdentity_110 ψ z w) ≤ starInProof (Z.g z) w) →
  ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.OrthonormalCondition b →
    ∀ (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (c : ℝ), (∀ q ∈ l, SubringMulVecCondition ψ q.1 q.2 ∧
      ∀ x w, starInProof (X.g x) (normLeSingle (q.2 x) w) ≤ c ^ 2 * starInProof (X.g x) w) →
      detIdentity ((l.map fun q => matrixInProof_100 b (K.flipCondition q.1)).prod *ᵥ co b (K.top fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det)) ≤
        C * ((n * c) ^ 2) ^ l.length * ∫ z, ‖F z‖ ^ 2 / (X.g (ψ z)).det.re ∂K.μ

def RealUnivCondition : Prop := SubmonoidModelCondition_5 fun _ _ _ _ _ _ _ _ K₀ K Φ => ArithmeticAbelianHeightsCondition_10 Φ → K₀.μ.real Set.univ = K.μ.real Set.univ

structure ToPData : Prop where
  L1 : MatrixConditionSubmonoidSingleData → PosDefStarCondition
  L2 : MvPolynomialEvalCondition_2 → SubmonoidConditionSubmonoidCondition
  SubmoduleFinrankCondition : BinaryPolynomialSourceConditionSub → PosDefStarCondition → SubmonoidConditionSubmonoidCondition → SubmonoidCompletionCondition
  ModelSequenceOfBlowupsCondition : BinaryPolynomialSourceConditionSub → PosDefStarCondition → SubmonoidConditionSubmonoidCondition → SubmonoidCompletionCondition → SubmonoidModelCondition_3
  LieSubmoduleCondition : BinaryPolynomialSourceConditionSub → RealUnivCondition

theorem ToPData.matrixAckMembership (R : ToPData) (h : BinaryPolynomialSourceConditionSub) : SubmonoidModelCondition_3 ∧ RealUnivCondition :=
  have l1 := R.L1 h.toMvPolynomialEvalCondition_2.toMatrixConditionSubmonoidSingleData
  have l2Impl := R.L2 h.toMvPolynomialEvalCondition_2
  ⟨R.ModelSequenceOfBlowupsCondition h l1 l2Impl (R.SubmoduleFinrankCondition h l1 l2Impl), R.LieSubmoduleCondition h⟩

end ProjectiveVarieties.Hodge
