import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.HolomorphicMaps.ToPChartAt
import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge
open SmoothHypersurfaces.Hodge

variable {n m r N : ℕ}

def linearIndependentIdentity (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def zMemRange (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def SourceCondition_3 {X : submonoidInProof_2 n} {Y : submonoidInProof_2 (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → EtaleCoordinates n X.M) (c' : EtaleCoordinates (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = linearIndependentIdentity fun i => c i (π y i)

structure SubmonoidSubmoduleReflSourceData (X : submonoidInProof_2 n) (Y : submonoidInProof_2 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  submoduleRefl : ∀ y, SourceCondition_3 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, starInProof (Y.g y) w = ∑ i, starInProof (X.g (π y i)) (zMemRange w i)

def summableBound {Z : submonoidInProof_2 m} {X : submonoidInProof_2 n} (ψ : Z.M → X.M) (c : EtaleCoordinates m Z.M) (c' : EtaleCoordinates n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def ContinuousEtaleCoordinatesCondition_2 {Z : submonoidInProof_2 (r * n)} {X : submonoidInProof_2 n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : EtaleCoordinates (r * n) Z.M) (c' : Fin r → EtaleCoordinates n X.M) (f : E (r * n) → ℂ), SourceChartAtCondition c ∧ z ∈ c.source ∧ AnalyticAtCondition_2 f (c z) ∧
    (∀ i, SourceChartAtCondition (c' i) ∧ ψ i z ∈ (c' i).source ∧ AnalyticAtCondition_2 (summableBound (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), toPDet_2 Ω c y = f y * (arithmeticEqMvPolynomial (fderiv ℝ (fun y => linearIndependentIdentity fun i => summableBound (ψ i) c (c' i) y) y)).det

def ChartAtSummableBoundCondition {Z : submonoidInProof_2 m} {X : submonoidInProof_2 n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  ModelCondition_2 ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, AbsoluteValueCastCondition μ c W z ∧ ∀ i, ∃ c' W', AbsoluteValueCastCondition ν c' W' (ψ i z) ∧
    AnalyticAtCondition_2 (fun y => chartAtInProof c' (summableBound (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (summableBound (ψ i) c c') y (W y) +
      W' (summableBound (ψ i) c c' y)) (c z)

def PosDefSourceCondition (Z : submonoidInProof_2 n) (g : Z.M → FlipCondition n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, SourceChartAtCondition c ∧ x ∈ c.source ∧ ContDiffAtCondition (pullToP g c) θ (c x)
abbrev submonoidInProof_2.existsEncArr (Z : submonoidInProof_2 n) (g : Z.M → FlipCondition n) (h : PosDefSourceCondition Z g) : submonoidInProof_2 n := { Z with g := g, pos := h.1, contDiffAtIdentity := h.2 }

def EtaleCoordinatesSourceCondition_5 {Z₀ Z : submonoidInProof_2 n} (g₀ : Z₀.M → FlipCondition n) (g : Z.M → FlipCondition n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M), SourceChartAtCondition c₀ → SourceChartAtCondition c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (realInProof_3 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), ContDiffAtCondition (pullToP g₀ c₀) realInProof_3 (c₀ x) ∧ ContDiffAtCondition (pullToP g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ toPEtaleCoordinates η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (totalDegreeEqElim j ∘L algebraicIndependentEqZero c₀ (pNeNatDegree_2 Φ c) y) - ∑ j, realInProof_3 y j • totalDegreeEqElim j + fderiv ℝ ψ y

def SourceAnalyticAtCondition {Z : submonoidInProof_2 n} (e : Z.M → FlipCondition N) (c : EtaleCoordinates n Z.M) (q : E n → E N) (x : Z.M) : Prop := SourceChartAtCondition c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ continuousLinearMapProj (q y) = e (c.symm y)
def PosSemidefEtaleCoordinatesCondition {Z : submonoidInProof_2 n} (e : Z.M → FlipCondition N) (γ : Z.M → FlipCondition n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → x ∈ c.source → ∃ q, SourceAnalyticAtCondition e c q x) ∧
  ∀ c q x, SourceAnalyticAtCondition e c q x → pullToP γ c =ᶠ[𝓝 (c x)] finiteDimensionalAdjoin q ∧ ContDiffAtCondition (pullToP γ c) (contDiffAtIdentity q) (c x)

def ModelInProof.idealInclusion {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n} (K : ModelInProof G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => matrixInProof_100 b (K.flipCondition μ)).prod *ᵥ co b (K.top Ω)

def SubmonoidEtaleCoordinatesCondition_4 : Prop := ∀ (n r : ℕ) (X : submonoidInProof_2 n), ∃ (Y : submonoidInProof_2 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), SubmonoidSubmoduleReflSourceData X Y π
def SubmonoidEtaleCoordinatesCondition_5 : Prop := ∀ (n r : ℕ) (X : submonoidInProof_2 n) (Y : submonoidInProof_2 (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), SubmonoidSubmoduleReflSourceData X Y π →
  (∀ c : Fin r → EtaleCoordinates n X.M, (∃ c', SourceCondition_3 π c c') ∧ ∀ c', SourceCondition_3 π c c' → (∀ i, SourceChartAtCondition (c i)) → SourceChartAtCondition c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = linearIndependentIdentity (fun i => toP (c i) (c i (π y i)) (zMemRange w i)) ∧
      chartAtInProof c' (c' y) w = linearIndependentIdentity fun i => chartAtInProof (c i) (c i (π y i)) (zMemRange w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → EtaleCoordinates n X.M) c' (W : Fin r → E n → E n) y, SourceCondition_3 π c c' → (∀ i, AbsoluteValueCastCondition ν (c i) (W i) (π y i)) →
      AbsoluteValueCastCondition ν' c' (fun z => linearIndependentIdentity fun i => W i (zMemRange z i)) y) ∧
    ∀ a : ℝ, (∀ x w, starInProof (X.g x) (normLeSingle (ν x) w) ≤ a ^ 2 * starInProof (X.g x) w) →
      ∀ y w, starInProof (Y.g y) (normLeSingle (ν' y) w) ≤ a ^ 2 * starInProof (Y.g y) w

def SubmonoidContinuousCondition : Prop := ∀ (n : ℕ) (Z X : submonoidInProof_2 n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ AnalyticAtCondition_2 (detLog ψ c c') (c z) ∧ AnalyticAtCondition_2 f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), toPDet_2 Ω c y = f y * (arithmeticEqMvPolynomial (fderiv ℝ (detLog ψ c c') y)).det) →
    ∃ F, ArithmeticHeightTransferCondition ψ F ∧ Ω = fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det

def PullFderivCondition : Prop := ∀ (n : ℕ) (g : E n → FlipCondition n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), AnalyticAtCondition_2 τ y₀ →
  ContDiffAtCondition g θ (τ y₀) → ContDiffAtCondition (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* arithmeticEqMvPolynomial (fderiv ℝ τ y)) y₀
def SubmonoidPullCondition : Prop := ∀ (n : ℕ) (Z X : submonoidInProof_2 n) (ψ : Z.M → X.M) (F : Z.M → ℂ), ArithmeticHeightTransferCondition ψ F →
  (∀ ε > (0 : ℝ), PosDefSourceCondition Z fun z => pull (matrixIdentity_110 ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (matrixIdentity_110 ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def ModelContinuousCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ G Z K => ∀ (g : Z.M → FlipCondition n) (h : PosDefSourceCondition Z g) (K' : ModelInProof G (Z.existsEncArr g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.existsEncArr g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.OrthonormalCondition b → K'.P.OrthonormalCondition b' → PosTopCardEventuallyCurryIffData (n := n) Ω → (∀ μ ∈ l, ModelCondition_2 μ ∧ submoduleInProof_3 (matrixInProof_100 b K.P.T) (matrixInProof_100 b (K.flipCondition μ)) (-2)) →
      detIdentity (K.idealInclusion b l Ω) ≤ detIdentity (K'.idealInclusion b' l Ω)

def SubmonoidModelCondition_6 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : submonoidInProof_2 n) (K : ModelInProof G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    ArithmeticHeightTransferCondition ψ F → K.P.OrthonormalCondition b → (∀ q ∈ l, SubringMulVecCondition ψ q.1 q.2 ∧ submoduleInProof_3 (matrixInProof_100 b K.P.T) (matrixInProof_100 b (K.flipCondition q.1)) (-2) ∧
      ∀ x w, starInProof (X.g x) (normLeSingle (q.2 x) w) ≤ a ^ 2 * starInProof (X.g x) w) →
      detIdentity (K.idealInclusion b (l.map Prod.fst) fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * detIdentity (K.idealInclusion b [] fun z => F z * (arithmeticEqMvPolynomial (matrixIdentity_110 ψ z)).det)
def SubmonoidModelCondition_8 : Prop := ∀ (n r m : ℕ) (G : NormedAddCommGroupNormedSpaceCond (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : submonoidInProof_2 (r * n)) (X : submonoidInProof_2 n)
  (K : ModelInProof G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), ContinuousEtaleCoordinatesCondition_2 ψ Ω → K.P.OrthonormalCondition b →
    (∀ i, ChartAtSummableBoundCondition ψ (μ i) (ν i) ∧ submoduleInProof_3 (matrixInProof_100 b K.P.T) (matrixInProof_100 b (K.flipCondition (μ i))) (-2) ∧
      ∀ x w, starInProof (X.g x) (normLeSingle (ν i x) w) ≤ a ^ 2 * starInProof (X.g x) w) →
      detIdentity (K.idealInclusion b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * detIdentity (K.idealInclusion b [] Ω)

def PosSemidefDetCondition : Prop := SubmonoidModelCondition_5 fun n _ _ _ _ _ Z₀ Z K₀ K Φ => ArithmeticAbelianHeightsCondition_10 Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → FlipCondition n) (γ : Fin r → Z.M → FlipCondition n),
  (∀ i, EtaleCoordinatesSourceCondition_5 (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def SubmonoidTraceCondition_2 : Prop := ∀ (n N : ℕ) (Z : submonoidInProof_2 n) (e : Z.M → FlipCondition N), (∀ x, ∃ c q, SourceAnalyticAtCondition e c q x) → ∃ γ, PosSemidefEtaleCoordinatesCondition e γ
def SubmonoidTraceCondition : Prop := ∀ (n N : ℕ) (Z₀ Z : submonoidInProof_2 n) (e₀ : Z₀.M → FlipCondition N) (e : Z.M → FlipCondition N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  PosSemidefEtaleCoordinatesCondition e₀ γ₀ → PosSemidefEtaleCoordinatesCondition e γ → ChartAtSubmonoidCondition Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → EtaleCoordinatesSourceCondition_5 γ₀ γ Φ

def SubmonoidModelCondition_7 : Prop := NormedAddCommGroupNormedSpace_22 fun n _ _ _ _ G => ∀ Z₀ : submonoidInProof_2 n, NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (O : Set B) (Z : B → submonoidInProof_2 n) Φ μ 𝓢,
  SubmonoidIsOpenIsOpenChartAtData O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : ModelInProof G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.OrthonormalCondition b → ∀ v,
    submoduleInProof_3 (matrixInProof_100 b K.P.T) (matrixInProof_100 b (K.flipCondition (μ t v))) (-2)
def DetIdentityCondition_2 : Prop := ProjectiveVarietiesCondition_56 fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  AnalyticAtExpCondition (fun t => detIdentity (x (s + t • w))) 0 (-(detIdentity (θ s w *ᵥ x s) / detIdentity (x s)))

def SubmonoidEtaleCoordinatesCondition_2 : Prop := ∀ (n : ℕ) (Z : submonoidInProof_2 n) (γ : Z.M → FlipCondition n),
  (∀ x, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧ x ∈ c.source ∧ ContinuousAt (pullToP γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def AnalyticAtContinuousAtCondition : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), AnalyticAtFderivCondition_2 p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, continuousLinearMapProj (q z) = continuousLinearMapProj (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => evalEqZero_12 p (fun _ => q z) (τ z)) y)

def ContinuousDetCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, PosTopCardEventuallyCurryIffData (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, toPDet_2 Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def AddSubmonoidProjectiveVarieties_5 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → addSubmonoidInProof N),
  ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ y ∈ U, ∀ x ∈ coneImpl (G y), ∀ v ν, (∀ j, instLogDetMax (G y) x ν j + eval x (elimGt d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ coneImpl (G (y + t • v))

def ConeIsCompactCondition : Prop := ∀ (N : ℕ) (J : Type) (G : J → addSubmonoidInProof N) (x : E N), (subringInProof_3 (gen G) (RingHom.id ℂ) x ↔ x ∈ coneImpl G) ∧
  (x ∈ coneImpl G → ∀ w, w ∈ ProjectiveVarieties.tangent (gen G) (RingHom.id ℂ) x ↔ instLogDetMax G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → continuousLinearMapProj (a • x) = continuousLinearMapProj x) ∧
  (x ≠ 0 → ContinuousAt continuousLinearMapProj x ∧ matrixInProof x x ≠ 0 ∧ ∀ z, z ≠ 0 → (continuousLinearMapProj x = continuousLinearMapProj z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (continuousLinearMapProj x * continuousLinearMapProj z) ≠ 0 ↔ matrixInProof x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ coneImpl G → instLogDetMax G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ coneImpl G ∧ ∀ w, instLogDetMax G (a • x) w = 0 ↔ instLogDetMax G x w = 0

def SubmoduleFinrankCondition_8 : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => matrixInProof_140 (x i) (A i a) (A i b)).det.re

def IsOpenSourceCondition_3 : Prop := AddSubmonoidProjectiveVarieties_3 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P → SubmonoidEtaleCoordinatesIsOpenData O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, ArithmeticAbelianHeightsCondition_10 (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ → ModelCondition_3 (μ' t v - μ)

structure DepConditionSourceData : Prop extends SubmoduleZModSourceData where
  (hMap_69 : SubmonoidModelCondition_8) (hMap_63 : PosSemidefDetCondition) (hMap_55 : SubmonoidTraceCondition_2) (hMap_89 : SubmonoidTraceCondition) (depCondition_4 : SubmonoidModelCondition_7) (hMap_75 : DetIdentityCondition_2) (hMap_68 : SubmonoidEtaleCoordinatesCondition_2)
  (hMap_61 : AnalyticAtContinuousAtCondition) (hMap_57 : ContinuousDetCondition) (hMap_73 : AddSubmonoidProjectiveVarieties_5) (sourceInProof_3 : ConeIsCompactCondition) (hMap_64 : SubmoduleFinrankCondition_8) (hMap_119 : IsOpenSourceCondition_3) (hMap_6 : IsOpenHomeomorphCondition)

structure ValuationSubringMatrixConditionData : Prop where
  IsNoetherianRingIsAlgebraicCondition : MvPolynomialEvalCondition_2 → SubmonoidEtaleCoordinatesCondition_4
  valuationSubringInProof_4 : MvPolynomialEvalCondition_2 → SubmonoidEtaleCoordinatesCondition_5
  MatrixIntermediateFieldCondition_4 : MvPolynomialEvalCondition_2 → NormedAddCommGroupNormedSpace_13 → SubmonoidContinuousCondition
  matrixCondition_7 : MatrixConditionSubmonoidSingleData → PullFderivCondition
  hMap_48 : MvPolynomialEvalCondition_2 → SubmonoidConditionSubmonoidCondition → PullFderivCondition → SubmonoidEtaleCoordinatesCondition_2 → SubmonoidPullCondition
  hMap_9 : BinaryPolynomialSourceConditionSub → SubmonoidEtaleCoordinatesCondition_2 → ModelContinuousCondition
  hMap_32 : BinaryPolynomialSourceConditionSub → SubmonoidConditionSubmonoidCondition → SubmonoidModelCondition_3 → SubmonoidPullCondition → ModelContinuousCondition → SubmonoidModelCondition_6
  hMap_69 : MvPolynomialEvalCondition_2 → SubmonoidConditionSubmonoidCondition → SubmonoidEtaleCoordinatesCondition_4 → SubmonoidEtaleCoordinatesCondition_5 → SubmonoidContinuousCondition → SubmonoidModelCondition_6 → SubmonoidModelCondition_8
  hMap_63 : BinaryPolynomialSourceConditionSub → RealUnivCondition → ModelContinuousCondition → SubmonoidEtaleCoordinatesCondition_2 → PosSemidefDetCondition
  hMap_55 : SubmoduleZModSourceData → ConeIsCompactCondition → SubmonoidTraceCondition_2
  hMap_89 : SubmoduleZModSourceData → ConeIsCompactCondition → SubmonoidTraceCondition
  depCondition_4 : BinaryPolynomialSourceConditionSub → ContinuousOnDepCondition → DepCondition_11 → SubmonoidModelCondition → SubmonoidModelCondition_7
  hMap_75 : NormedAddCommGroupInnerProduct_7 → MatrixAnalyticAtCondition → DetIdentityCondition_2
  hMap_68 : MvPolynomialEvalCondition_2 → SubmonoidEtaleCoordinatesCondition_2
  hMap_61 : PosDefMatrixCondition → ConeIsCompactCondition → AnalyticAtContinuousAtCondition
  hMap_57 : MvPolynomialEvalCondition_2 → ContinuousDetCondition
  hMap_73 : AddSubmonoidProjectiveVarieties → ConeIsCompactCondition → AddSubmonoidProjectiveVarieties_5
  sourceInProof_3 : ConeIsCompactCondition
  hMap_64 : NormedAddCommGroupInnerProduct_7 → SubmoduleFinrankCondition_8
  hMap_119 : SubmoduleZModSourceData → IsOpenSourceCondition_3

theorem ValuationSubringMatrixConditionData.matrixAckMembership (R : ValuationSubringMatrixConditionData) (o : SubmoduleZModSourceData) (optionEquivLeftEqPolynomial : SubmonoidConditionSubmonoidCondition) (ol : SubmonoidModelCondition_3) (pMemIdeal : RealUnivCondition) (matrixInProof_8 : ContinuousOnDepCondition)
    (minpolyIdentity : DepCondition_11) (morSubalgebraEndGt : MatrixAnalyticAtCondition) (matrixInProof_6 : IsOpenHomeomorphCondition) : DepConditionSourceData :=
  have h : BinaryPolynomialSourceConditionSub := o.toPostCarrier.toBinaryPolynomialSourceConditionSub
  have c : MvPolynomialEvalCondition_2 := h.toMvPolynomialEvalCondition_2
  have hSource := R.hMap_68 c
  have q6 := R.hMap_9 h hSource
  ⟨o, R.hMap_69 c optionEquivLeftEqPolynomial (R.IsNoetherianRingIsAlgebraicCondition c) (R.valuationSubringInProof_4 c) (R.MatrixIntermediateFieldCondition_4 c o.sourceInProof_2) (R.hMap_32 h optionEquivLeftEqPolynomial ol (R.hMap_48 c optionEquivLeftEqPolynomial (R.matrixCondition_7 c.toMatrixConditionSubmonoidSingleData) hSource) q6), R.hMap_63 h pMemIdeal q6 hSource,
    R.hMap_55 o R.sourceInProof_3, R.hMap_89 o R.sourceInProof_3, R.depCondition_4 h matrixInProof_8 minpolyIdentity o.depCondition, R.hMap_75 o.M1Impl morSubalgebraEndGt, hSource, R.hMap_61 o.xNeZeroIsHomogeneousXNotMem R.sourceInProof_3, R.hMap_57 c, R.hMap_73 o.logLeSubmodule R.sourceInProof_3,
    R.sourceInProof_3, R.hMap_64 o.M1Impl, R.hMap_119 o, matrixInProof_6⟩

end ProjectiveVarieties.Hodge
