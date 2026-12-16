import P.ShafarevichVarieties.CompactComplexManifolds.EtaleCoordinates

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

def ContDiffAtCondition_5 : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => (∀ (g : E n → FlipCondition n) θ y₀, ContDiffAtCondition g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.contDiffAtInProof (fun z => G.e (∑ j, θ z j • totalDegreeEqElim j) (f z)) y + G.e (∑ j, θ y j • totalDegreeEqElim j) (G.contDiffAtInProof f y) = I • G.L (g y) (f y) ∧
      G.contDiffAtInProof (fun z => G.L (g z) (f z)) y = G.L (g y) (G.contDiffAtInProof f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, isPullbackSpec k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ normLeSingle (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ MatrixSingleCondition (fderiv ℝ W y)) ∧
      ∀ w, normLeSingle (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • isPullbackSpec k W y

def SubmonoidIsLocalizationCondition : Prop := ∀ (n : ℕ) (Z : submonoidInProof_2 n),
  (∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → SourceChartAtCondition_2 c ∧ ∀ y ∈ c.target, MatrixSingleCondition (toP c y) ∧ MatrixSingleCondition (chartAtInProof c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ chartAtInProof (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ y ∈ c.target, toP c y ∘L chartAtInProof c y = .id ℝ _ ∧ chartAtInProof c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → SourceChartAtCondition_2 c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (algebraicIndependentEqZero c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L algebraicIndependentEqZero c c' (c x) ∧ chartAtInProof c' (c' x) = algebraicIndependentEqZero c c' (c x) ∘L chartAtInProof c (c x) ∧
    algebraicIndependentEqZero c' c (c' x) ∘L algebraicIndependentEqZero c c' (c x) = .id ℝ _ ∧
    (SourceChartAtCondition c → SourceChartAtCondition c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ MatrixSingleCondition (algebraicIndependentEqZero c c' (c x)))) ∧
  (∀ c : EtaleCoordinates n Z.M, (∀ x ∈ c.source, ∃ c', SourceChartAtCondition_2 c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (algebraicIndependentEqZero c' c (c' x)).det) → SourceChartAtCondition_2 c) ∧
  ∀ c : EtaleCoordinates n Z.M, (∀ x ∈ c.source, ∃ c' : EtaleCoordinates n Z.M, SourceChartAtCondition c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → SourceChartAtCondition c

def SubmonoidCondition_11 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : NormedAddCommGroupNormedSpaceCond n V) (_Z : submonoidInProof_2 n), Prop) : Prop := NormedAddCommGroupNormedSpace_22 fun n V _ _ _ G => ∀ Z : submonoidInProof_2 n, p n V G Z

def SubmonoidConditionRepCondition : Prop := SubmonoidCondition_11 fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, SourceChartAtCondition_2 c → x ∈ c.source →
    u x = G.Γ (chartAtInProof c (c x)) (G.rep u c (c x)) ∧
      ∀ c', SourceChartAtCondition_2 c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (algebraicIndependentEqZero c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → SourceContDiffAtCondition_2 (G.rep u)) ∧
  (∀ u : Z.M → V, SourceContDiffAtCondition_2 (G.rep u) → SourceContDiffAtCondition_2 (G.rep (G.matrixInProof_35 u)) ∧ ∀ c, SourceChartAtCondition_2 c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.matrixInProof_35 u) c y = G.contDiffAtInProof (G.rep u c) y) ∧
  ∀ (c : EtaleCoordinates n Z.M) (K : Set (E n)) (f : E n → V), SourceChartAtCondition_2 c → K ⊆ c.target → IsCompactContDiffCondition K f → SourceContDiffAtCondition_2 (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.matrixInProof_35 (G.ext c f) = G.ext c (G.contDiffAtInProof f)

def SubmonoidConditionSourceCondition : Prop := SubmonoidCondition_11 fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.toPChartAt a c) (c x)) → SourceContDiffAtCondition_2 (G.toPChartAt a)) ∧
  (∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ y ∈ c.target, (∀ a, (SourceContDiffAtCondition_2 (G.toPChartAt a) → ContDiffAt ℝ ∞ (G.toPChartAt a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.toPChartAt a c y (G.rep u c y)) ∧
      ∀ a', G.toPChartAt (a * a') c y = G.toPChartAt a c y * G.toPChartAt a' c y) ∧
    G.toPChartAt 1 c y = 1 ∧ G.toPChartAt (fun _ => G.h) c y = G.h ∧ ∀ η, G.toPChartAt (fun x => G.e (η x)) c y = G.e (toPEtaleCoordinates η c y)) ∧
  (∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c → ∀ y ∈ c.target, (pullToP Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => pullToP Z.g c z j k) y) ∧ G.toPChartAt (fun _ => G.N) c y = G.N ∧
    G.toPChartAt (fun x => G.L (Z.g x)) c y = G.L (pullToP Z.g c y) ∧ G.toPChartAt (fun x => G.Λ (Z.g x)) c y = G.Λ (pullToP Z.g c y) ∧
    G.toPChartAt (fun x => G.σ (Z.g x)) c y = G.σ (pullToP Z.g c y) ∧
    (∀ μ, G.toPChartAt (fun x => G.flipCondition (μ x)) c y = G.flipCondition (chartAtToP μ c y) ∧ G.toPChartAt (fun x => G.flipCondition_2 (μ x)) c y = G.flipCondition_2 (chartAtToP μ c y)) ∧
    (∀ w, G.toPChartAt (fun x => G.lieLeNorm (w x)) c y = G.lieLeNorm (chartAtEtaleCoordinates w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = toPDet_2 Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    SourceContDiffAtCondition_2 (G.toPChartAt a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def SubmonoidEtaleCoordinatesCondition : Prop := ∀ (n : ℕ) (Z : submonoidInProof_2 n) (c c' : EtaleCoordinates n Z.M) (x : Z.M), SourceChartAtCondition c → SourceChartAtCondition c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, AbsoluteValueCastCondition μ c W x → AbsoluteValueCastCondition μ c' (fun y => algebraicIndependentEqZero c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x → AbsoluteValueCastCondition μ c' (chartAtEtaleCoordinates w c') x) ∧ (∀ Ω : Z.M → ℂ, PosTopCardEventuallyCurryIffData (n := n) Ω → AnalyticAtCondition_2 (toPDet_2 Ω c) (c x)) ∧
    pullToP Z.g c (c x) = pull (algebraicIndependentEqZero c c' (c x)) (pullToP Z.g c' (c' x))

def SubmonoidCondition_5 : Prop := ∀ (n : ℕ) (Z : submonoidInProof_2 n), ∃ μ, Z.IsFiniteMeasureIsOpenPosMeasure μ

structure SubmonoidEtaleCoordinatesTargetData {n m : ℕ} (Z : submonoidInProof_2 n) (c : Fin m → EtaleCoordinates n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  differentiableAtGtTop : ∀ l, SourceChartAtCondition (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, IsCompactContDiffCondition (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def SubmonoidEtaleCoordinatesCondition_3 : Prop := (∀ (n : ℕ) (Z : submonoidInProof_2 n) (c : Z.M → EtaleCoordinates n Z.M) (U : Z.M → Set (E n)),
    (∀ x, SourceChartAtCondition (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), SubmonoidEtaleCoordinatesTargetData Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', IsCompactContDiffCondition K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), IsCompactContDiffCondition K χ → IsCompactContDiffCondition K fun y => β (χ y) (f y)

def idealEqLog {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) (Z : submonoidInProof_2 n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def PairPtsCondition : Prop := SubmonoidCondition_11 fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, SourceContDiffAtCondition_2 (G.rep u) → SourceContDiffAtCondition_2 (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.IsFiniteMeasureIsOpenPosMeasure μ → ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : EtaleCoordinates n Z.M) (K : Set (E n)), SourceChartAtCondition_2 c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * idealEqLog G Z u (c.symm y) ∧ idealEqLog G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def NormedAddCommGroupInnerProduct_3 : Prop := SubmonoidCondition_11 fun _ _ _ _ _ G Z => Nonempty (ModelInProof G Z)

def ContinuousEtaleCoordinatesCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z K =>
  (∀ s, Continuous (idealEqLog G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, idealEqLog G Z (K.ι s') x ≤ ε * idealEqLog G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : EtaleCoordinates n Z.M) (A : Set (E n)), SourceChartAtCondition_2 c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, IsCompactContDiffCondition A f → K.ι s = G.ext c f → ‖s‖ ≤ C * l2Impl f) ∧
  (∀ (m : ℕ) (c : Fin m → EtaleCoordinates n Z.M) (A : Fin m → Set (E n)), (∀ l, SourceChartAtCondition_2 (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def RepCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z K => (∀ a, SourceContDiffAtCondition_2 (G.toPChartAt a) → K.SubmoduleCondition_5 (K.optionEquivLeftEqAeval_3 a) a) ∧
  (∀ X a, K.SubmoduleCondition_5 X a → K.optionEquivLeftEqAeval_3 a = X) ∧ (∀ u, SourceContDiffAtCondition_2 (G.rep u) → K.ι (K.natDegreeIdentity u) = u) ∧
  (∀ y ∈ K.P.vanishingIdealIff, ∃ a, SourceContDiffAtCondition_2 (G.toPChartAt a) ∧ K.SubmoduleCondition_5 y a) ∧ K.SubmoduleCondition_5 K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.SubmoduleCondition_5 K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.SubmoduleCondition_5 X a →
    K.SubmoduleCondition_5 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : EtaleCoordinates n Z.M) s, SourceChartAtCondition c → ∀ y ∈ c.target, G.rep (K.ι (K.P.grpOver s)) c y = G.linearEquivOfLinearMap (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.endInProof_2 s)) c y = G.contDiffAtInProof_3 (G.rep (K.ι s) c) y

def ProjectiveVarietiesCondition_44 : Prop := CharZeroIsHomogeneousCondition_3 fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def ProjectiveVarietiesCondition_54 : Prop := CharZeroIsHomogeneousCondition_3 fun _ _ _ _ _ _ _ K => K.P.CommuteSubmoduleCompletionData

section sourceInProof_6
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n}

def addIdentity_66 (G : NormedAddCommGroupNormedSpaceCond n V) (c : EtaleCoordinates n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def ProjectiveVarietiesCondition_32 (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, IsCompactContDiffCondition A f → (∃ A', IsCompactContDiffCondition A' (F f)) ∧ l2Impl (F f) ≤ M * l2Impl f ∧
  ∀ A' f' (a : ℂ), IsCompactContDiffCondition A' f' → F (a • f + f') = a • F f + F f'

def AddIdentityCondition (K : ModelInProof G Z) {m : ℕ} (c : Fin m → EtaleCoordinates n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, addIdentity_66 G (c l) (fun y => χ l y • 1) (normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end sourceInProof_6

def EtaleCoordinatesTargetCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z K => ∀ (c : EtaleCoordinates n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), SourceChartAtCondition_2 c →
  A ⊆ c.target → IsCompactContDiffCondition A α → IsCompactContDiffCondition A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), ProjectiveVarietiesCondition_32 F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = addIdentity_66 G c α F β (K.ι s)

def EtaleCoordinatesCondition_14 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : NormedAddCommGroupInnerProductData S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → EtaleCoordinates n Z.M) A χ κ J, SubmonoidEtaleCoordinatesTargetData Z c A χ → ContDiffTsupportCondition κ → AddIdentityCondition K c χ κ J →
    p K.S K.P J

def EtaleCoordinatesCondition_15 : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → EtaleCoordinates n Z.M) A χ κ, SubmonoidEtaleCoordinatesTargetData Z c A χ →
  ContDiffTsupportCondition κ → ∃ J, AddIdentityCondition K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def AtTopCondition_8 : Prop := EtaleCoordinatesCondition_14 fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def AtTopCondition_7 : Prop := EtaleCoordinatesCondition_14 fun _ _ _ P J => ∀ b ∈ P.vanishingIdealIff, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def AtTopCondition_6 : Prop := EtaleCoordinatesCondition_14 fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def ProjectiveVarietiesCondition_52 : Prop := EtaleCoordinatesCondition_14 fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def SubmonoidCondition_10 : Prop := ∀ (n : ℕ) (Z₀ Z : submonoidInProof_2 n) (Φ : Z₀.M ≃ₜ Z.M),
  (ChartAtSubmonoidCondition Φ → ChartAtSubmonoidCondition Φ.symm ∧ ∀ c, SourceChartAtCondition_2 c → SourceChartAtCondition_2 (pNeNatDegree_2 Φ c)) ∧
  (ChartAtCondition Φ → ChartAtSubmonoidCondition Φ ∧ ∀ c, SourceChartAtCondition c → SourceChartAtCondition (pNeNatDegree_2 Φ c))

def SubmonoidModelCondition_5 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : NormedAddCommGroupNormedSpaceCond n V) (Z₀ Z : submonoidInProof_2 n) (modelInProof_52 : ModelInProof G Z₀) (_K : ModelInProof G Z) (hEquiv_3 : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z K => ∀ (Z₀ : submonoidInProof_2 n) (K₀ : ModelInProof G Z₀) (Φ : Z₀.M ≃ₜ Z.M), ChartAtSubmonoidCondition Φ → p n V G Z₀ Z K₀ K Φ

def SourceCondition : Prop := SubmonoidModelCondition_5 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, TargetRepCondition K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def SourceRepCondition : Prop := SubmonoidModelCondition_5 fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', TargetRepCondition K₀ K Φ e → TargetRepCondition K K₀ Φ.symm e' →
  K.P.NEqCompletionData K₀.P e e' ∧ ∀ X a, K.SubmoduleCondition_5 X a → ∀ c c₀, SourceChartAtCondition_2 c → SourceChartAtCondition_2 c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (depInProof_6 e e' X s)) c₀ (c₀ x) = (G.Γ (algebraicIndependentEqZero c₀ (pNeNatDegree_2 Φ c) (c₀ x)) * G.toPChartAt a c (c (Φ x)) *
      G.Γ (algebraicIndependentEqZero (pNeNatDegree_2 Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def DepCondition_15 : Prop := SubmonoidModelCondition_5 fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', TargetRepCondition K₀ K Φ e → TargetRepCondition K K₀ Φ.symm e' →
  ArithmeticAbelianHeightsCondition_10 Φ → NormedAddCommGroupInnerProductData.CompletionCondition K₀.d (depInProof_6 e e' K.P.L - K₀.P.L)

def CommuteGrpOverCondition : Prop := CharZeroIsHomogeneousCondition_3 fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, ModelCondition_2 μ →
  K.SubmoduleCondition_5 (K.flipCondition μ) (fun x => G.flipCondition (μ x)) ∧ K.SubmoduleCondition_5 (K.flipCondition_2 μ) (fun x => G.flipCondition_2 (μ x)) ∧ Commute (padicIntIffValuation (K.flipCondition μ)) K.P.grpOver ∧
  submoduleInProof_3 K.P.N (K.flipCondition μ) (-2) ∧ (∀ u v, K.P.Q (K.flipCondition μ u) v = K.P.Q u (K.flipCondition_2 μ v)) ∧ (ModelCondition_3 μ → NormedAddCommGroupInnerProductData.CompletionCondition K.P.grpOver (K.flipCondition μ))

def IsOpenContDiffOnCondition_4 : Prop := ∀ n : ℕ, NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def SubmonoidCondition_9 : Prop := ∀ (n : ℕ) (Z₀ : submonoidInProof_2 n), NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (O : Set B) (Z : B → submonoidInProof_2 n) Φ μ 𝓢,
  SubmonoidIsOpenIsOpenChartAtData O Z Z₀ Φ μ 𝓢 → ∀ t : O, ChartAtSubmonoidCondition (Φ t) ∧ (∀ v, ModelCondition_2 (μ t v)) ∧
    ∀ (a : ℂ) v w x, normLeSingle (μ t (a • v + w) x) = a • normLeSingle (μ t v x) + normLeSingle (μ t w x)

def SubmonoidModelCondition_9 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : NormedAddCommGroupNormedSpaceCond n V) (Z₀ : submonoidInProof_2 n) (K₀ : ModelInProof G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (setInProof_9 : Set B) (Z : B → submonoidInProof_2 n) (K : ∀ t, ModelInProof G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (setInProof_18 : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (complexInProof_28 : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z₀ K₀ => NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (O : Set B) (Z : B → submonoidInProof_2 n) (K : ∀ t, ModelInProof G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), SubmonoidIsOpenIsOpenChartAtData O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, TargetRepCondition K₀ (K t) (Φ t) (e t) ∧ TargetRepCondition (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def ContinuousOnDepCondition : Prop := SubmonoidModelCondition_9 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => depInProof_6 (e t) (e' t) (K t).P.σ) O
def DepCondition_11 : Prop := SubmonoidModelCondition_9 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  ExpLogCondition_2 (fun t => depInProof_6 (e t) (e' t) (K t).P.N - depInProof_6 (e s) (e' s) (K s).P.N -
    (2 : ℂ) • depInProof_6 (e s) (e' s) ((K s).flipCondition (μ s (t - s)) + (K s).flipCondition_2 (μ s (t - s)))) s
def DifferentiableOnTopCondition : Prop := SubmonoidModelCondition_9 fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def RegularImpl : Prop := CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), NormedAddCommGroupInnerProductData.subfieldInProof_3 K.P.grpOver u a →
  (degreeOfEqMinpoly n 0 (K.P.N - K.P.h)).completion u = u → degreeOfEqMinpoly n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : EtaleCoordinates n Z.M) (f : E n → V), SourceChartAtCondition c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.linearEquivOfLinearMap f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.grpOver s = a

def CompletionSubmoduleCompletion : Prop := CharZeroIsHomogeneousCondition_3 fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.submoduleCompletion_3ᗮ →
  (∀ x, degreeOfEqMinpoly n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ degreeOfEqMinpoly n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : EtaleCoordinates n Z.M) (f : E n → V), SourceChartAtCondition c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.linearEquivOfLinearMap f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.submoduleCompletion_3ᗮ ∧ K.P.grpOver s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ degreeOfEqMinpoly n k (G.N + G.h) (K.ι s x) = K.ι s x

structure MatrixConditionSubmonoidSingleData : Prop where
  (A0Impl : NormedAddCommGroupNormedSpace_18) (A1 : ProjectiveVarietiesCondition_7) (A2 : CommuteSubmoduleCondition) (LieVanishingIdealCondition : MatrixBijectiveConditionCondition)
  (B1Impl : GrpOverSubmoduleCondition) (MatrixDetCondition : SubmoduleCompletionGrpOverCondition) (MvPowerSeriesMonomialCondition : FiniteDimensionalSubmoduleCondition_2) (IntermediateFieldFiniteDimensional_3 : SubmoduleCompletionGrpOverCondition_2) (SubmoduleSpanCondition_5 : CompletionFinrankCondition) (MvPowerSeriesSliceCondition : MatrixCondition_5) (IsStrictTotalOrderCondition : DepMatrixCondition)
  (matrixCondition_14 : MatrixMatrixCondition_8)
  (EvalEvalCondition : DetPullCondition) (submonoidInProof : ContDiffAtCondition_3) (G2 : ContinuousLinearMapContDiffCondition) (MvPolynomialIdealCondition : SingleCondition) (subgroupInProof_6 : PosDefCommuteCondition) (AddValuationCondition : PosDefCommuteCondition_2) (MvPolynomialTotalDegreeCondition_6 : PosDefStarCondition_2)
  (MinpolyIdentitySubDepCondition : TopCondition_2)
  (E1Impl : ContDiffAtCondition_2) (E2 : ContDiffAtFderivCondition) (E3 : ContDiffAtCondition_7) (FullCondition : CthickeningCondition) (E6 : ContDiffAtCondition_6) (E7 : NormedAddCommGroupNormedSpace_24) (E8 : ContDiffAtCondition_5) (valueEqZero_27 : IsOpenContDiffOnCondition_4)
  (M0 : BijectiveInlIdentityCondition)

structure MvPolynomialEvalCondition_2 : Prop extends MatrixConditionSubmonoidSingleData where
  (D1 : SubmonoidIsLocalizationCondition) (D2 : SubmonoidConditionRepCondition) (MatrixIntermediateFieldCondition_2 : SubmonoidConditionSourceCondition) (hMap_46 : SubmonoidEtaleCoordinatesCondition) (MatrixSubringIdentityCondition : SubmonoidEtaleCoordinatesCondition_3) (hMap_37 : PairPtsCondition) (hMap_22 : ContinuousEtaleCoordinatesCondition)
  (repCondition : RepCondition) (colIdentityMemValuationSubring : SubmonoidCondition_10) (J0Impl : EtaleCoordinatesTargetCondition)

structure BinaryPolynomialSourceConditionSub : Prop extends MvPolynomialEvalCondition_2 where
  (IdealMvPolynomialCondition_5 : SubmonoidModelCondition_4) (hMap_34 : TopGrpOverCondition) (K1 : CommuteGrpOverCondition) (BinaryPolynomialImpl : SourceCondition) (subIff : SourceRepCondition) (ModelSpecCondition : DepCondition_15) (Vleft : SubmonoidCondition_9)

structure TruncCarrier : Prop where
  A0Impl : NormedAddCommGroupNormedSpace_18
  A1 : ProjectiveVarietiesCondition_7
  A2 : CommuteSubmoduleCondition
  BallEncardCondition : ProjectiveVarietiesCondition_7 → NormedRingNormedAlgebraCondition_2
  BallSigCondition : NormedRingNormedAlgebraCondition
  BallDifferentiableOnCondition : NormedAddCommGroupNormedSpace_18 → ProjectiveVarietiesCondition_7 → NormedRingNormedAlgebraCondition_2 → NormedRingNormedAlgebraCondition → CStarAlgebraBijectiveCondition
  CardBallCondition : NormedAddCommGroupNormedSpace_18 → ProjectiveVarietiesCondition_7 → NormedRingNormedAlgebraCondition_2 → NormedRingNormedAlgebraCondition → NormedRingNormedAlgebraCondition_3
  LieVanishingIdealCondition : ProjectiveVarietiesCondition_7 → CStarAlgebraBijectiveCondition → NormedRingNormedAlgebraCondition_3 → MatrixBijectiveConditionCondition
  C0 : ProjectiveVarietiesCondition_7 → BijectiveInlIdentityCondition → MatrixSubmoduleCondition_11
  C1 : BijectiveInlIdentityCondition → GeneralPositionContinuousAtCondition
  C2Impl : NormedAddCommGroupInnerProduct_7 → MatrixAnalyticAtCondition → AnalyticAtMatrixGramCondition_2
  fEqFinrank : BijectiveInlIdentityCondition → NormedAddCommGroupInnerProduct_7 → MatrixCommuteCondition → MatrixAnalyticAtCondition → MatrixSubmoduleCondition_11 → AnalyticAtMatrixGramCondition
  logHeightDistinct : ContinuousOnMetricCondition → GeneralPositionContinuousAtCondition → AnalyticAtMatrixGramCondition → DifferentiableOnBallCondition_6
  B1Impl : ProjectiveVarietiesCondition_7 → CommuteSubmoduleCondition → GrpOverSubmoduleCondition
  B2Impl : NormedAddCommGroupInnerProduct_14
  MatrixDetCondition : GrpOverSubmoduleCondition → NormedAddCommGroupInnerProduct_14 → SubmoduleCompletionGrpOverCondition
  MvPowerSeriesMonomialCondition : GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → FiniteDimensionalSubmoduleCondition_2
  IntermediateFieldFiniteDimensional_3 : GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → FiniteDimensionalSubmoduleCondition_2 → SubmoduleCompletionGrpOverCondition_2
  SubmoduleSpanCondition_5 : ProjectiveVarietiesCondition_7 → GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → SubmoduleCompletionGrpOverCondition_2 → CompletionFinrankCondition
  MvPowerSeriesSliceCondition : CommuteSubmoduleCondition → GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → SubmoduleCompletionGrpOverCondition_2 → CompletionFinrankCondition → MatrixCondition_5
  IsStrictTotalOrderCondition : ProjectiveVarietiesCondition_7 → GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → SubmoduleCompletionGrpOverCondition_2 → CompletionFinrankCondition → MatrixCondition_5 → DepMatrixCondition
  matrixCondition_9 : GrpOverSubmoduleCondition → MatrixCondition_5 → ContinuousOnRepCondition
  matrixCondition_14 : ProjectiveVarietiesCondition_7 → GrpOverSubmoduleCondition → CompletionFinrankCondition → MatrixCondition_5 → ContinuousOnRepCondition → MatrixMatrixCondition_8
  EvalEvalCondition : DetPullCondition
  submonoidInProof : ContDiffAtCondition_3
  G2 : DetPullCondition → ContinuousLinearMapContDiffCondition
  MvPolynomialIdealCondition : DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition
  subgroupInProof_6 : ProjectiveVarietiesCondition_7 → CommuteSubmoduleCondition → DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition → PosDefCommuteCondition
  AddValuationCondition : ProjectiveVarietiesCondition_7 → DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition → PosDefCommuteCondition → PosDefCommuteCondition_2
  MvPolynomialTotalDegreeCondition_6 : ProjectiveVarietiesCondition_7 → DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition → PosDefCommuteCondition → PosDefCommuteCondition_2 → PosDefStarCondition_2
  MinpolyIdentitySubDepCondition : ProjectiveVarietiesCondition_7 → SingleCondition → TopCondition_2
  E1Impl : DetPullCondition → SingleCondition → ContDiffAtCondition_2
  E2 : ContinuousLinearMapContDiffCondition → SingleCondition → ContDiffAtCondition_2 → ContDiffAtFderivCondition
  E3 : ContDiffAtCondition_7
  SubPairwiseCondition : NormedAddCommGroupNormedSpace_20
  FullCondition : ContDiffAtCondition_2 → NormedAddCommGroupNormedSpace_20 → CthickeningCondition
  E6 : NormedAddCommGroupNormedSpace_20 → ContDiffAtCondition_6
  E7 : ContDiffAtCondition_3 → NormedAddCommGroupNormedSpace_20 → CthickeningCondition → ContDiffAtCondition_5 → NormedAddCommGroupNormedSpace_24
  E8 : DetPullCondition → SingleCondition → ContDiffAtCondition_2 → ContDiffAtCondition_5
  valueEqZero_27 : IsOpenContDiffOnCondition_4
  D1 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition
  D2 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition
  MatrixIntermediateFieldCondition_2 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidEtaleCoordinatesCondition → SubmonoidConditionSourceCondition
  hMap_46 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidEtaleCoordinatesCondition
  submonoidCondition : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionSourceCondition → SubmonoidCondition_5
  MatrixSubringIdentityCondition : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidEtaleCoordinatesCondition_3
  hMap_37 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition → SubmonoidConditionSourceCondition → PairPtsCondition
  submonoidCondition_4 : MvPolynomialEvalCondition_2 → SubmonoidCondition_5 → NormedAddCommGroupInnerProduct_3
  hMap_22 : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition → SubmonoidConditionSourceCondition → PairPtsCondition → ContinuousEtaleCoordinatesCondition
  repCondition : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition → SubmonoidConditionSourceCondition → SubmonoidEtaleCoordinatesCondition_3 → PairPtsCondition → ContinuousEtaleCoordinatesCondition → RepCondition
  hMap_150 : MvPolynomialEvalCondition_2 → ProjectiveVarietiesCondition_44
  hMap_83 : MvPolynomialEvalCondition_2 → ProjectiveVarietiesCondition_44 → ProjectiveVarietiesCondition_54
  colIdentityMemValuationSubring : SubmonoidIsLocalizationCondition → SubmonoidCondition_10
  J0Impl : MatrixConditionSubmonoidSingleData → SubmonoidConditionRepCondition → SubmonoidEtaleCoordinatesCondition_3 → ContinuousEtaleCoordinatesCondition → EtaleCoordinatesTargetCondition
  LamAlgebraicNumbersCondition : MvPolynomialEvalCondition_2 → EtaleCoordinatesCondition_15
  NumberFieldIsCMCondition : MvPolynomialEvalCondition_2 → AtTopCondition_8
  IdealCondition : MvPolynomialEvalCondition_2 → AtTopCondition_7
  SubmoduleIdealConditionCondition : MvPolynomialEvalCondition_2 → AtTopCondition_6
  GcdCondition_2 : MvPolynomialEvalCondition_2 → ProjectiveVarietiesCondition_52
  hMap_34 : MvPolynomialEvalCondition_2 → TopGrpOverCondition
  K1 : MvPolynomialEvalCondition_2 → CommuteGrpOverCondition
  BinaryPolynomialImpl : MvPolynomialEvalCondition_2 → SourceCondition
  subIff : MvPolynomialEvalCondition_2 → SourceCondition → SourceRepCondition
  ModelSpecCondition : MvPolynomialEvalCondition_2 → SourceRepCondition → DepCondition_15
  Vleft : MvPolynomialEvalCondition_2 → SubmonoidCondition_9
  Vright : BinaryPolynomialSourceConditionSub → ContinuousOnDepCondition
  MvPolynomialHasSumCondition : BinaryPolynomialSourceConditionSub → DepCondition_11
  ContainsSpecialLinearCardCondition_9 : BinaryPolynomialSourceConditionSub → DifferentiableOnTopCondition
  T1 : BinaryPolynomialSourceConditionSub → RegularImpl
  T2Impl : BinaryPolynomialSourceConditionSub → RegularImpl → CompletionSubmoduleCompletion
  OfFunCondition : BinaryPolynomialSourceConditionSub → CompletionMatrixCondition
  OfFunCondition_2 : BinaryPolynomialSourceConditionSub → SubmonoidModelCondition_2
  depCondition : BinaryPolynomialSourceConditionSub → ContinuousOnDepCondition → DepCondition_11 → DifferentiableOnTopCondition → SubmonoidModelCondition
  valuationSubringInProof_15 : BinaryPolynomialSourceConditionSub → CompletionSubmoduleCompletion → CompletionMatrixCondition_2

structure CramerGeneratesSolutionsGlobalData : Prop where
  (M0 : BijectiveInlIdentityCondition) (M1Impl : NormedAddCommGroupInnerProduct_7) (NumberFieldValuationCondition : MatrixCommuteCondition) (NumberFieldValuationCondition_2 : MatrixAnalyticAtCondition) (S1 : ContinuousOnMetricCondition)

structure PostCarrier : Prop extends BinaryPolynomialSourceConditionSub where
  (OfFunCondition : CompletionMatrixCondition) (OfFunCondition_2 : SubmonoidModelCondition_2) (depCondition : SubmonoidModelCondition) (valuationSubringInProof_15 : CompletionMatrixCondition_2) (T2Impl : CompletionSubmoduleCompletion)
  (C1 : GeneralPositionContinuousAtCondition) (C2Impl : AnalyticAtMatrixGramCondition_2) (fEqFinrank : AnalyticAtMatrixGramCondition) (logHeightDistinct : DifferentiableOnBallCondition_6) (M1Impl : NormedAddCommGroupInnerProduct_7)

theorem TruncCarrier.lib (R : TruncCarrier) (o : CramerGeneratesSolutionsGlobalData) : MatrixConditionSubmonoidSingleData :=
  have a3 := R.BallEncardCondition R.A1
  have b1Impl := R.B1Impl R.A1 R.A2
  have b3Impl := R.MatrixDetCondition b1Impl R.B2Impl
  have b4Impl := R.MvPowerSeriesMonomialCondition b1Impl b3Impl
  have pointSubmoduleLePow := R.IntermediateFieldFiniteDimensional_3 b1Impl b3Impl b4Impl
  have phiInProof := R.SubmoduleSpanCondition_5 R.A1 b1Impl b3Impl pointSubmoduleLePow
  have phiInProof_2 := R.MvPowerSeriesSliceCondition R.A2 b1Impl b3Impl pointSubmoduleLePow phiInProof
  have g2 := R.G2 R.EvalEvalCondition
  have continuousLinearMapInProof := R.MvPolynomialIdealCondition R.EvalEvalCondition g2
  have subgroupInProof_2 := R.subgroupInProof_6 R.A1 R.A2 R.EvalEvalCondition g2 continuousLinearMapInProof
  have decayLog := R.AddValuationCondition R.A1 R.EvalEvalCondition g2 continuousLinearMapInProof subgroupInProof_2
  have e1 := R.E1Impl R.EvalEvalCondition continuousLinearMapInProof
  have e5 := R.FullCondition e1 R.SubPairwiseCondition
  have e8 := R.E8 R.EvalEvalCondition continuousLinearMapInProof e1
  ⟨R.A0Impl, R.A1, R.A2, R.LieVanishingIdealCondition R.A1 (R.BallDifferentiableOnCondition R.A0Impl R.A1 a3 R.BallSigCondition) (R.CardBallCondition R.A0Impl R.A1 a3 R.BallSigCondition), b1Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2,
    R.IsStrictTotalOrderCondition R.A1 b1Impl b3Impl pointSubmoduleLePow phiInProof phiInProof_2, R.matrixCondition_14 R.A1 b1Impl phiInProof phiInProof_2 (R.matrixCondition_9 b1Impl phiInProof_2), R.EvalEvalCondition, R.submonoidInProof, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, R.MvPolynomialTotalDegreeCondition_6 R.A1 R.EvalEvalCondition g2 continuousLinearMapInProof subgroupInProof_2 decayLog,
    R.MinpolyIdentitySubDepCondition R.A1 continuousLinearMapInProof, e1, R.E2 g2 continuousLinearMapInProof e1, R.E3, e5, R.E6 R.SubPairwiseCondition, R.E7 R.submonoidInProof R.SubPairwiseCondition e5 e8, e8, R.valueEqZero_27, o.M0⟩

theorem TruncCarrier.calc (R : TruncCarrier) (o : CramerGeneratesSolutionsGlobalData) : MvPolynomialEvalCondition_2 :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.MatrixIntermediateFieldCondition_2 l d1 (R.hMap_46 l d1)
  have valuationIdentity_8 := R.MatrixSubringIdentityCondition l d1
  have valueEqZero_18 := R.hMap_37 l d1 d2 d3
  have eventuallyMem := R.hMap_22 l d1 d2 d3 valueEqZero_18
  ⟨l, d1, d2, d3, R.hMap_46 l d1, valuationIdentity_8, valueEqZero_18, eventuallyMem, R.repCondition l d1 d2 d3 valuationIdentity_8 valueEqZero_18 eventuallyMem, R.colIdentityMemValuationSubring d1, R.J0Impl l d2 valuationIdentity_8 eventuallyMem⟩

theorem TruncCarrier.chartAtUniv (R : TruncCarrier) (o : CramerGeneratesSolutionsGlobalData) : SubmonoidModelCondition_4 := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.submonoidCondition_4 c (R.submonoidCondition c.toMatrixConditionSubmonoidSingleData c.D1 c.MatrixIntermediateFieldCondition_2) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.MatrixSubringIdentityCondition.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.differentiableAtGtTop x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.FullCondition.1 n
  obtain ⟨J, hJImpl, hb, hs⟩ := R.LamAlgebraicNumbersCondition c n V G Z K m _ A χ κ hp hκ
  have h2 := R.NumberFieldIsCMCondition c n V G Z K m _ A χ κ J hp hκ hJImpl
  have hP : K.P.CompletionCondition_2 := ⟨R.hMap_83 c (R.hMap_150 c) n V G Z K, J, hs, hb, h2.1, R.IdealCondition c n V G Z K m _ A χ κ J hp hκ hJImpl, h2.2,
    R.SubmoduleIdealConditionCondition c n V G Z K m _ A χ κ J hp hκ hJImpl, R.GcdCondition_2 c n V G Z K m _ A χ κ J hp hκ hJImpl⟩
  exact ⟨hP, (c.MvPowerSeriesMonomialCondition K.S K.P hP).2.1⟩

theorem TruncCarrier.matrixAckMembership (R : TruncCarrier) (o : CramerGeneratesSolutionsGlobalData) : PostCarrier :=
  have c := R.calc o
  have p3Impl := R.subIff c (R.BinaryPolynomialImpl c)
  have h : BinaryPolynomialSourceConditionSub := ⟨c, R.chartAtUniv o, R.hMap_34 c, R.K1 c, R.BinaryPolynomialImpl c, p3Impl, R.ModelSpecCondition c p3Impl, R.Vleft c⟩
  have t2 := R.T2Impl h (R.T1 h)
  have c3Impl := R.fEqFinrank o.M0 o.M1Impl o.NumberFieldValuationCondition o.NumberFieldValuationCondition_2 (R.C0 R.A1 o.M0)
  ⟨h, R.OfFunCondition h, R.OfFunCondition_2 h, R.depCondition h (R.Vright h) (R.MvPolynomialHasSumCondition h) (R.ContainsSpecialLinearCardCondition_9 h), R.valuationSubringInProof_15 h t2, t2, R.C1 o.M0, R.C2Impl o.M1Impl o.NumberFieldValuationCondition_2, c3Impl,
    R.logHeightDistinct o.S1 (R.C1 o.M0) c3Impl, o.M1Impl⟩

end ProjectiveVarieties.Hodge
