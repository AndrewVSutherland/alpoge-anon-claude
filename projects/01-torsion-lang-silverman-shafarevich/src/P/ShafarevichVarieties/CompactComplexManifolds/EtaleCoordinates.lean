import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

variable {n : ℕ}

abbrev EtaleCoordinates (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section MatrixLinearIndependentCondition
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def algebraicIndependentEqZero (c c' : EtaleCoordinates n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : EtaleCoordinates n M) (y : E n) : E n →L[ℝ] E n := algebraicIndependentEqZero c (chartAt (E n) (c.symm y)) y
def chartAtInProof (c : EtaleCoordinates n M) (y : E n) : E n →L[ℝ] E n := algebraicIndependentEqZero (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def SourceChartAtCondition_2 (c : EtaleCoordinates n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (algebraicIndependentEqZero c (chartAt (E n) x₀) (c x)).det
def SourceChartAtCondition (c : EtaleCoordinates n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def pullToP (g : M → FlipCondition n) (c : EtaleCoordinates n M) (y : E n) : FlipCondition n := pull (toP c y) (g (c.symm y))
def chartAtEtaleCoordinates (w : M → E n) (c : EtaleCoordinates n M) (y : E n) : E n := chartAtInProof c y (w (c.symm y))
def chartAtToP (μ : M → E n →L[ℝ] E n) (c : EtaleCoordinates n M) (y : E n) : E n →L[ℝ] E n := chartAtInProof c y ∘L μ (c.symm y) ∘L toP c y
def toPEtaleCoordinates (η : M → E n →L[ℝ] ℂ) (c : EtaleCoordinates n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def toPDet_2 (Ω : M → ℂ) (c : EtaleCoordinates n M) (y : E n) : ℂ := (arithmeticEqMvPolynomial (toP c y)).det * Ω (c.symm y)

def SourceContDiffAtCondition_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : EtaleCoordinates n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, SourceChartAtCondition c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def ContDiffAtCondition (g : E n → FlipCondition n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, isPullbackSpec k (fun z => θ z j) y = g y j k ∧ primrecGtEncode k (fun z => θ z j) y = primrecGtEncode j (fun z => θ z k) y

def PosTopCardEventuallyCurryIffData (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : EtaleCoordinates n M, SourceChartAtCondition c ∧ x ∈ c.source ∧ AnalyticAtCondition_2 (toPDet_2 Ω c) (c x)

def AbsoluteValueCastCondition (μ : M → E n →L[ℝ] E n) (c : EtaleCoordinates n M) (W : E n → E n) (x : M) : Prop := SourceChartAtCondition c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ normLeSingle (chartAtToP μ c y) = normLeSingle (fderiv ℝ W y)

def ModelCondition_2 (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, AbsoluteValueCastCondition μ c W x
def ModelCondition_3 (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

def NormedAddCommGroupNormedSpaceCond.rep (u : M → V) (c : EtaleCoordinates n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def NormedAddCommGroupNormedSpaceCond.toPChartAt (a : M → V →L[ℂ] V) (c : EtaleCoordinates n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (chartAtInProof c y)
def NormedAddCommGroupNormedSpaceCond.matrixInProof_35 (u : M → V) (x : M) : V := G.contDiffAtInProof (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def NormedAddCommGroupNormedSpaceCond.ext (c : EtaleCoordinates n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (chartAtInProof c (c x)) (f (c x))

end MatrixLinearIndependentCondition

structure submonoidInProof_2 (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [existsValuationSubringAlgebraMap : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  differentiableAtGtTop : ∀ x : M, SourceChartAtCondition (chartAt (E n) x)
  g : M → FlipCondition n
  pos : ∀ x, (g x).PosDef
  contDiffAtIdentity : ∀ x : M, ∃ c θ, SourceChartAtCondition c ∧ x ∈ c.source ∧ ContDiffAtCondition (pullToP g c) θ (c x)

attribute [instance] submonoidInProof_2.top submonoidInProof_2.t2 submonoidInProof_2.existsValuationSubringAlgebraMap submonoidInProof_2.ch
instance (Z : submonoidInProof_2 n) : MeasurableSpace Z.M := borel Z.M
instance (Z : submonoidInProof_2 n) : BorelSpace Z.M := ⟨rfl⟩

def submonoidInProof_2.IsFiniteMeasureIsOpenPosMeasure (Z : submonoidInProof_2 n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure ModelInProof (G : NormedAddCommGroupNormedSpaceCond n V) (Z : submonoidInProof_2 n) where
  μ : Measure Z.M
  integralIdentity : Z.IsFiniteMeasureIsOpenPosMeasure μ
  S : Type
  [grp : NormedAddCommGroup S]
  [withLpEqStar : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ SourceContDiffAtCondition_2 (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.matrixInProof_35 (ι s)

attribute [instance] ModelInProof.grp ModelInProof.withLpEqStar

namespace ModelInProof
variable {G : NormedAddCommGroupNormedSpaceCond n V} {Z Z₀ : submonoidInProof_2 n} (K : ModelInProof G Z)

def SubmoduleCondition_5 (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def optionEquivLeftEqAeval_3 (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.SubmoduleCondition_5 X a then h.choose else 0
open Classical in
def natDegreeIdentity (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : NormedAddCommGroupInnerProductData K.S := ⟨n, K.d, K.optionEquivLeftEqAeval_3 fun _ => G.N, K.optionEquivLeftEqAeval_3 fun x => G.L (Z.g x), K.optionEquivLeftEqAeval_3 fun x => G.Λ (Z.g x), K.optionEquivLeftEqAeval_3 fun _ => G.h⟩
def flipCondition (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.optionEquivLeftEqAeval_3 fun x => G.flipCondition (μ x)
def flipCondition_2 (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.optionEquivLeftEqAeval_3 fun x => G.flipCondition_2 (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.natDegreeIdentity fun x => Ω x • G.top
def finrankLeMinpoly : ℕ := Module.finrank ℂ K.P.submoduleCompletion_3
end ModelInProof

def pNeNatDegree_2 {Z₀ Z : submonoidInProof_2 n} (Φ : Z₀.M ≃ₜ Z.M) (c : EtaleCoordinates n Z.M) : EtaleCoordinates n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def ChartAtSubmonoidCondition {Z₀ Z : submonoidInProof_2 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, SourceChartAtCondition_2 (pNeNatDegree_2 Φ (chartAt (E n) z))
def ChartAtCondition {Z₀ Z : submonoidInProof_2 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, SourceChartAtCondition (pNeNatDegree_2 Φ (chartAt (E n) z))

def TargetRepCondition {G : NormedAddCommGroupNormedSpaceCond n V} {Z₀ Z : submonoidInProof_2 n} (K₀ : ModelInProof G Z₀) (K : ModelInProof G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, SourceChartAtCondition_2 c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (pNeNatDegree_2 Φ c) y = G.rep (K.ι s) c y

def ArithmeticAbelianHeightsCondition_10 {Z₀ Z : submonoidInProof_2 n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : EtaleCoordinates n Z₀.M)
  (c : EtaleCoordinates n Z.M) (realInProof_3 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), SourceChartAtCondition c₀ ∧ SourceChartAtCondition c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContDiffAtCondition (pullToP Z₀.g c₀) realInProof_3 (c₀ x) ∧ ContDiffAtCondition (pullToP Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      toPEtaleCoordinates η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (totalDegreeEqElim j ∘L algebraicIndependentEqZero c₀ (pNeNatDegree_2 Φ c) y) - ∑ j, realInProof_3 y j • totalDegreeEqElim j + fderiv ℝ ψ y

section ZModInfFinAbsoluteValueData
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure SubmonoidEtaleCoordinatesIsOpenData (O : Set B) (Z : B → submonoidInProof_2 n) (Z₀ : submonoidInProof_2 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : EtaleCoordinates n Z₀.M)
    (c : ∀ t : O, EtaleCoordinates n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  sourceInProof_4 : SourceChartAtCondition c₀
  differentiableAtGtTop : ∀ t, SourceChartAtCondition (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → FlipCondition n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → pullToP (Z t).g (c t) (φ (y, t)) = γ (y, t)
  elimGt : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, normLeSingle X = normLeSingle (chartAtToP (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → toPDet_2 (Ω t) (c t) (φ (y, t)) = F (y, t)

structure SubmonoidIsOpenIsOpenChartAtData (O : Set B) (Z : B → submonoidInProof_2 n) (Z₀ : submonoidInProof_2 n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, SubmonoidEtaleCoordinatesIsOpenData O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, ArithmeticAbelianHeightsCondition_10 (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, PosTopCardEventuallyCurryIffData (n := n) (Ω t)

end ZModInfFinAbsoluteValueData

def CharZeroIsHomogeneousCondition_3 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : NormedAddCommGroupNormedSpaceCond n V) (Z : submonoidInProof_2 n) (_K : ModelInProof G Z), Prop) : Prop :=
  NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ (Z : submonoidInProof_2 n) (K : ModelInProof G Z), p n V G Z K

def SubmonoidModelCondition_4 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∀ Z : submonoidInProof_2 n, Nonempty (ModelInProof G Z) ∧
  ∀ K : ModelInProof G Z, K.P.CompletionCondition_2 ∧ ∃ b : Fin K.finrankLeMinpoly → Completion K.S, K.P.OrthonormalCondition b

def CompletionMatrixCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.OrthonormalCondition b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, ModelCondition_2 μ → ModelCondition_2 μ' →
    (∀ a : ℂ, ModelCondition_2 (a • μ + μ') ∧ K.flipCondition (a • μ + μ') = a • K.flipCondition μ + K.flipCondition μ') ∧
    (ModelCondition_3 (μ - μ') → matrixInProof_100 b (K.flipCondition μ) = matrixInProof_100 b (K.flipCondition μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, starInProof (Z.g x) (normLeSingle (μ x) w) ≤ c ^ 2 * starInProof (Z.g x) w) → ‖inlIdentity (matrixInProof_100 b (K.flipCondition μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def SubmonoidModelCondition_2 : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ G Z K => ∀ (Z₀ : submonoidInProof_2 n) (K₀ : ModelInProof G Z₀) (Φ : Z₀.M ≃ₜ Z.M), ChartAtCondition Φ →
  ArithmeticAbelianHeightsCondition_10 Φ → K.finrankLeMinpoly = K₀.finrankLeMinpoly ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.OrthonormalCondition b →
    K₀.P.OrthonormalCondition b₀ → ∀ μ μ₀, (∀ x, ∃ c W, AbsoluteValueCastCondition μ c W (Φ x) ∧ AbsoluteValueCastCondition μ₀ (pNeNatDegree_2 Φ c) W x) →
      ‖inlIdentity (matrixInProof_100 b (K.flipCondition μ))‖ = ‖inlIdentity (matrixInProof_100 b₀ (K₀.flipCondition μ₀))‖

def SubmonoidModelCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ G Z₀ K₀ => NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (O : Set B) (Z : B → submonoidInProof_2 n)
  (K : ∀ t, ModelInProof G (Z t)) Φ μ 𝓢, SubmonoidIsOpenIsOpenChartAtData O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).finrankLeMinpoly = K₀.finrankLeMinpoly ∧ ∀ v, ModelCondition_2 (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.OrthonormalCondition (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = matrixInProof_100 (b t) ((K t).flipCondition (μ t v))) ∧
        AddSubmonoidMatrixCommCommuteData n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def CompletionMatrixCondition_2 : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.OrthonormalCondition b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), PosTopCardEventuallyCurryIffData (n := n) Ω → (∀ x, Ω x ≠ 0) → matrixInProof_100 b (K.flipCondition μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, AbsoluteValueCastCondition μ c W x ∧ ContDiffAtCondition (pullToP Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, isPullbackSpec k φ y = ∑ j, W y j * pullToP Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, SourceChartAtCondition c → x ∈ c.source → AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, isPullbackSpec k (f ∘ c.symm) (c x) = ∑ j, chartAtEtaleCoordinates w c (c x) j * pullToP Z.g c (c x) j k

def TopGrpOverCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, PosTopCardEventuallyCurryIffData (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.grpOver (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end ProjectiveVarieties.Hodge
