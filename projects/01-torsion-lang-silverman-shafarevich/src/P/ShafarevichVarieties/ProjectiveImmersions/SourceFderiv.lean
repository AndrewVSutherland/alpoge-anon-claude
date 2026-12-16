import P.ShafarevichVarieties.CompactComplexManifolds.EtaleCoordinates
import P.ShafarevichVarieties.GoodReductionOfForms.AnalyticOnNhdInvariant

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

variable {n N k : ℕ} {J : Type}

def matrixInProof (x y : E N) : ℂ := star x ⬝ᵥ y
def continuousLinearMapProj (x : E N) : FlipCondition N := Matrix.of fun i j => x i * star (x j) / matrixInProof x x

def matrixInProof_140 (x u u' : E N) : ℂ := matrixInProof u' u / matrixInProof x x - matrixInProof x u * matrixInProof u' x / matrixInProof x x ^ 2

def natAbsEqFactorial (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def finiteDimensionalAdjoin (p : E n → E N) (y : E n) : FlipCondition n := Matrix.of fun j l => matrixInProof_140 (p y) (natAbsEqFactorial p y j) (natAbsEqFactorial p y l)
def contDiffAtIdentity (p : E n → E N) (y : E n) (j : Fin n) : ℂ := matrixInProof (p y) (natAbsEqFactorial p y j) / matrixInProof (p y) (p y)
def evalEqZero_12 (p Y : E n → E N) (y : E n) : E n := (fun l => matrixInProof_140 (p y) (Y y) (natAbsEqFactorial p y l)) ᵥ* (finiteDimensionalAdjoin p y)⁻¹

def AnalyticAtFderivCondition_2 (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def instLogDetMax (G : J → addSubmonoidInProof N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def IdealIndRenameBindData (G : J → addSubmonoidInProof N) (ε : M → FlipCondition N) (c : EtaleCoordinates n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAtFderivCondition_2 p y ∧ p y ∈ coneImpl G ∧ continuousLinearMapProj (p y) = ε (c.symm y) ∧
    ∀ w, instLogDetMax G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def SourceCondition_2 (ε : M → FlipCondition N) (c : EtaleCoordinates n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), AnalyticAtFderivCondition_2 p y ∧ continuousLinearMapProj (p y) = ε (c.symm y)

def IsEmbeddingRangeCondition (G : J → addSubmonoidInProof N) (ε : M → FlipCondition N) : Prop := IsEmbedding ε ∧ Set.range ε = continuousLinearMapProj '' coneImpl G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → addSubmonoidInProof N) (ε : M → FlipCondition N) (c : EtaleCoordinates n M) (p Y : E n → E N) (x : M) : Prop := SourceChartAtCondition c ∧ IdealIndRenameBindData G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, instLogDetMax G (p y) (Y y) j + eval (p y) (ξ j) = 0

def IsHomogeneousEtaleCoordinates (d : ℕ) (G ξ : J → addSubmonoidInProof N) (ε : M → FlipCondition N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : EtaleCoordinates n M) p x, SourceChartAtCondition c → IdealIndRenameBindData G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : EtaleCoordinates n M) p Y x, Loc G ξ ε c p Y x → AbsoluteValueCastCondition μ c (-evalEqZero_12 p Y) x
end

structure AddSubmonoidFormIsHomogeneousData (d : ℕ) (G : J → addSubmonoidInProof N) (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : IsEmbeddingRangeCondition G ε
  differentiableAtGtTop : ∀ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ↔ ∀ x ∈ c.source, ∃ p, IdealIndRenameBindData G ε c p x
  metric : ∀ (c : EtaleCoordinates n Z.M) p x, SourceChartAtCondition c → IdealIndRenameBindData G ε c p x → pullToP Z.g c =ᶠ[𝓝 (c x)] finiteDimensionalAdjoin p

structure InrInlCondition_4 (G : E k → J → addSubmonoidInProof N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  opensImpl : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  analyticAtGtPolynomial : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ coneImpl (G t) ∩ Ω ∧ matrixInProof l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, instLogDetMax (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  gEqInl : ∀ t ∈ O, ∀ z ∈ coneImpl (G t) ∩ Ω, matrixInProof l z = 1 → L z ∈ D ∧ P (L z, t) = z

def AddSubmonoidProjectiveVarieties_3 (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → addSubmonoidInProof N) (Z : E k → submonoidInProof_2 n)
    (_ε : ∀ t, (Z t).M → FlipCondition N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → addSubmonoidInProof N) (Z : E k → submonoidInProof_2 n) (ε : ∀ t, (Z t).M → FlipCondition N), ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G →
    (∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def PosDefMatrixCondition : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), AnalyticAtFderivCondition_2 p y → (∀ᶠ z in 𝓝 y, AnalyticAtFderivCondition_2 p z) ∧ (finiteDimensionalAdjoin p y).PosDef ∧
  ContDiffAtCondition (finiteDimensionalAdjoin p) (contDiffAtIdentity p) y ∧ (∀ w, starInProof (finiteDimensionalAdjoin p y) w = (matrixInProof_140 (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, evalEqZero_12 p Y y = w ↔ ∀ u, matrixInProof_140 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (evalEqZero_12 p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, isPullbackSpec l (fun z => matrixInProof (p z) (Y z) / matrixInProof (p z) (p z)) y = ∑ j, evalEqZero_12 p Y y j * finiteDimensionalAdjoin p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (evalEqZero_12 p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), AnalyticAtFderivCondition_2 p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → finiteDimensionalAdjoin p y = pull (fderiv ℝ τ y) (finiteDimensionalAdjoin p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → evalEqZero_12 p' Y' (τ y) = fderiv ℝ τ y (evalEqZero_12 p Y y))

def TopologicalSpaceAddSubmonoid : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → addSubmonoidInProof N) (ε : M → FlipCondition N) (c c' : EtaleCoordinates n M)
  (p p' : E n → E N) (x : M), (IdealIndRenameBindData G ε c p x → SourceCondition_2 ε c p x ∧ ∀ᶠ y in 𝓝 (c x), IdealIndRenameBindData G ε c p (c.symm y)) ∧
    (SourceCondition_2 ε c p x → SourceCondition_2 ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → IdealIndRenameBindData G ε c' p' x → IdealIndRenameBindData G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def NormedAddCommGroupNormedSpace_13 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), AnalyticAtCondition_2 f y → AnalyticAt ℂ f y

def AddSubmonoidProjectiveVarieties : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → addSubmonoidInProof N),
  ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ s ∈ U, ∀ x ∈ coneImpl (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), InrInlCondition_4 G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ matrixInProof l x = 1

def AddSubmonoidIsOpenCondition : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → addSubmonoidInProof N) Ω (D : Set (E n)) O l L P, InrInlCondition_4 G Ω D O l L P →
  D.Nonempty → ∃ A : Set (FlipCondition N), IsOpen A ∧ ∃ f : FlipCondition N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → FlipCondition N), IsEmbeddingRangeCondition (G t) ε → ∃ c : EtaleCoordinates n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = continuousLinearMapProj (P (c x, t)) ∧ IdealIndRenameBindData (G t) ε c (fun y => P (y, t)) x

def AddSubmonoidProjectiveVarieties_2 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → addSubmonoidInProof N),
  ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ s ∈ U, ∃ (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N), AddSubmonoidFormIsHomogeneousData d (G s) Z ε

def EtaleCoordinatesSourceCondition : Prop := ∀ (n : ℕ) (Z : submonoidInProof_2 n) (𝓦 : EtaleCoordinates n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → SourceChartAtCondition c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → AnalyticAtCondition_2 (fun y => W' (c' (c.symm y)) - algebraicIndependentEqZero c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → AbsoluteValueCastCondition μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = algebraicIndependentEqZero c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', AbsoluteValueCastCondition μ c W x ∧ AbsoluteValueCastCondition μ' c W' x ∧ 𝓦 c (W - W') x) → ModelCondition_3 (μ - μ'))

def AddSubmonoidIsHomogeneousCondition : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → addSubmonoidInProof N) (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N), AddSubmonoidFormIsHomogeneousData d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : EtaleCoordinates n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, IsHomogeneousEtaleCoordinates (n := n) d G ξ ε μ) ∧
    IsHomogeneousEtaleCoordinates (n := n) d G 0 ε 0 ∧ ∀ μ, IsHomogeneousEtaleCoordinates (n := n) d G ξ ε μ → ModelCondition_2 μ ∧ (∀ μ', IsHomogeneousEtaleCoordinates d G ξ ε μ' → ModelCondition_3 (μ - μ')) ∧
      ∀ (a : ℂ) finiteIndexInProof μ', IsHomogeneousEtaleCoordinates d G finiteIndexInProof ε μ' → IsHomogeneousEtaleCoordinates d G (a • ξ + finiteIndexInProof) ε (a • μ + μ')) ∧
  AddSubmonoidProjectiveVarieties_3 fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ) ∧
    ∀ (c : EtaleCoordinates n (Z t).M) (P : E n × E k → E N) x, SourceChartAtCondition c → IdealIndRenameBindData (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ coneImpl (G q.2)) →
        Loc (G t) (elimGt d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def ContDiffAtDifferentiableAtCondition : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def MetricSpaceTopologicalSpaceCondition : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure AddSubmonoidEtaleCoordinatesIsOpen (G : E k → J → addSubmonoidInProof N) (O : Set (E k)) (Z : E k → submonoidInProof_2 n) (ε : ∀ t, (Z t).M → FlipCondition N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : EtaleCoordinates n (Z s).M) (c : ∀ t : O, EtaleCoordinates n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  sourceInProof_4 : SourceChartAtCondition c₀
  differentiableAtGtTop : ∀ t, SourceChartAtCondition (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    IdealIndRenameBindData (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ IdealIndRenameBindData (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ coneImpl (G q.2)) ∧ matrixInProof (P (y, s)) (P (φ (y, t), t)) ≠ 0

def IsOpenSourceCondition_2 : Prop := AddSubmonoidProjectiveVarieties_3 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def AddSubmonoidEtaleCoordinates : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → addSubmonoidInProof N) (Z₀ Z : submonoidInProof_2 n) (ε₀ : Z₀.M → FlipCondition N) (ε : Z.M → FlipCondition N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : FlipCondition N), AddSubmonoidFormIsHomogeneousData d G₀ Z₀ ε₀ → AddSubmonoidFormIsHomogeneousData d G Z ε → (∀ x, ∃ (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M), ∃ p₀ p,
    SourceChartAtCondition c₀ ∧ SourceChartAtCondition c ∧ IdealIndRenameBindData G₀ ε₀ c₀ p₀ x ∧ IdealIndRenameBindData G ε c p (Φ x) ∧ matrixInProof (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → ArithmeticAbelianHeightsCondition_10 Φ

def ElimGtCondition : Prop := AddSubmonoidProjectiveVarieties_3 fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', SubmonoidIsOpenIsOpenChartAtData O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ → ModelCondition_3 (μ' t v - μ)

def AddSubmonoidDetCondition : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → addSubmonoidInProof N) (Z₀ Z : submonoidInProof_2 n) (ε₀ : Z₀.M → FlipCondition N) (ε : Z.M → FlipCondition N)
  (g : FlipCondition N), AddSubmonoidFormIsHomogeneousData d G₀ Z₀ ε₀ → AddSubmonoidFormIsHomogeneousData d G Z ε → g.det ≠ 0 → (∀ x, x ∈ coneImpl G₀ ↔ g *ᵥ x ∈ coneImpl G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, ChartAtCondition Φ ∧ ArithmeticAbelianHeightsCondition_10 Φ ∧ ∀ (c : EtaleCoordinates n Z.M), (SourceChartAtCondition c ↔ SourceChartAtCondition (pNeNatDegree_2 Φ c)) ∧
      ∀ p x, IdealIndRenameBindData G₀ ε₀ (pNeNatDegree_2 Φ c) p x ↔ IdealIndRenameBindData G ε c (fun y => g *ᵥ p y) (Φ x)

def AddSubmonoidProjectiveVarieties_4 : Prop := AddSubmonoidProjectiveVarieties_3 fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → addSubmonoidInProof N) (g : E k → FlipCondition N) (t v : E k) (Z' : submonoidInProof_2 n)
  (ε' : Z'.M → FlipCondition N) μ μ', ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ coneImpl (G' y) ↔ g y *ᵥ x ∈ coneImpl (G y)) → t ∈ U → AddSubmonoidFormIsHomogeneousData d (G' t) Z' ε' →
  IsHomogeneousEtaleCoordinates d (G t) (elimGt d G t v) (ε t) μ → IsHomogeneousEtaleCoordinates d (G' t) (elimGt d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    ChartAtCondition Φ ∧ ArithmeticAbelianHeightsCondition_10 Φ ∧ (∀ x, ∃ c W, AbsoluteValueCastCondition μ c W (Φ x) ∧ AbsoluteValueCastCondition μ₀ (pNeNatDegree_2 Φ c) W x) ∧ ModelCondition_3 (μ₀ - μ')

def AnalyticAtMatrixCondition_2 : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), AnalyticAtFderivCondition_2 p y → AnalyticAt ℂ Y y →
  matrixInProof_140 (p y) (fderiv ℂ p y (normLeSingle (fderiv ℝ (evalEqZero_12 p Y) y) u)) (fderiv ℂ p y u') =
    matrixInProof_140 (p y) (Y y - fderiv ℂ p y (evalEqZero_12 p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def AddSubmonoidCoeffCondition_2 : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → addSubmonoidInProof N) (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N) μ
  (R ρ : ℝ), AddSubmonoidFormIsHomogeneousData d G Z ε → IsHomogeneousEtaleCoordinates d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ coneImpl G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (adjugateEqPerm G ι κ)‖) →
    ∀ x w, starInProof (Z.g x) (normLeSingle (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * starInProof (Z.g x) w

def AddSubmonoidIdealCondition : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → addSubmonoidInProof N) (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N) γ, AddSubmonoidFormIsHomogeneousData d G Z ε →
  IsHomogeneousEvalCondition n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, PosTopCardEventuallyCurryIffData (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def fractionRingSubalgebraOpens_2 : Prop := AddSubmonoidProjectiveVarieties_3 fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → addSubmonoidInProof N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), IsHomogeneousEtaleCoordinates d (G t) ξ (ε t) μ → (∀ c x, SourceChartAtCondition c → x ∈ c.source → AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, isPullbackSpec l (f ∘ c.symm) (c x) = ∑ j, chartAtEtaleCoordinates w c (c x) j * pullToP (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAtCondition_14 (coneImpl (G t)) (Y i)) ∧ ∀ x ∈ coneImpl (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def AddSubmonoidModelCondition (n d : ℕ) (θ : AddSubmonoidIsFormCondition N J) : Prop := ∃ (m : ℕ) (Γ : NormedAddCommGroupNormedSpaceCond n (Fin m → ℂ)) (Z : (J → addSubmonoidInProof N) → submonoidInProof_2 n)
  (ε : ∀ G, (Z G).M → FlipCondition N) (K : ∀ G, ModelInProof Γ (Z G)), ∀ G, (∃ (Z' : submonoidInProof_2 n) (ε' : Z'.M → FlipCondition N), AddSubmonoidFormIsHomogeneousData d G Z' ε') →
    AddSubmonoidFormIsHomogeneousData d G (Z G) (ε G) ∧ ∀ r, (K G).finrankLeMinpoly = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier), (K G).P.OrthonormalCondition b ∧
        ∀ ξ μ, IsHomogeneousEtaleCoordinates d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (matrixInProof_100 b ((K G).flipCondition μ)))

def ProjectiveVarietiesCondition_59 (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (matrixInProof_961 : AddSubmonoidIsFormCondition N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : AddSubmonoidIsFormCondition N J), AddSubmonoidModelCondition n d θ → q n N d J θ

def ProjectiveVarietiesCondition_36 : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : AddSubmonoidIsFormCondition N J, AddSubmonoidModelCondition n d θ

def ProjectiveVarietiesMatrixCondition : Prop := ProjectiveVarietiesCondition_59 fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ AddSubmonoidMatrixCommCommuteData n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪polynomialMvPolynomial d θ G t v, polynomialMvPolynomial d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪inlIdentity (θ' t v), inlIdentity (θ' t w)⟫_ℂ

def ProjectiveVarietiesCondition_30 : Prop := ProjectiveVarietiesCondition_59 fun n _ d _ _ θ => ∀ a b, ∃ c, ProjectiveVarieties.PosContContinuousOnAnalyticOnNhdData n d a b c θ

def ProjectiveVarietiesCondition_51 : Prop := ProjectiveVarietiesCondition_59 fun n _ d _ _ θ => ConeEvalCondition n d 1 0 θ

structure SubmoduleZModSourceData_2 : Prop where
  xNeZeroIsHomogeneousXNotMem : PosDefMatrixCondition
  injectiveNeSubmatrix : TopologicalSpaceAddSubmonoid
  logLeSubmodule : AddSubmonoidProjectiveVarieties
  finitePlaceLeHeight : AddSubmonoidIsOpenCondition
  aLeCard : NormedAddCommGroupNormedSpace_13 → PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → AddSubmonoidProjectiveVarieties_2
  NumberFieldValuationCondition_3 : NormedAddCommGroupNormedSpace_13 → EtaleCoordinatesSourceCondition
  submoduleZMod_5 : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → EtaleCoordinatesSourceCondition → AddSubmonoidIsHomogeneousCondition
  sourceInProof_5 : ContDiffAtDifferentiableAtCondition
  sourceInProof : MetricSpaceTopologicalSpaceCondition
  hMap_29 : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → ContDiffAtDifferentiableAtCondition → MetricSpaceTopologicalSpaceCondition → IsOpenSourceCondition_2
  hMap_16 : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidEtaleCoordinates
  hMap_20 : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → EtaleCoordinatesSourceCondition → AddSubmonoidIsHomogeneousCondition → IsOpenSourceCondition_2 → AddSubmonoidEtaleCoordinates → ElimGtCondition
  hMap_52 : TopologicalSpaceAddSubmonoid → AddSubmonoidEtaleCoordinates → AddSubmonoidDetCondition
  hMap_33 : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → EtaleCoordinatesSourceCondition → AddSubmonoidIsHomogeneousCondition → AddSubmonoidDetCondition → AddSubmonoidProjectiveVarieties_4
  hMap_24 : PosDefMatrixCondition → AnalyticAtMatrixCondition_2
  hMap_43 : PosDefMatrixCondition → AnalyticAtMatrixCondition_2 → AddSubmonoidCoeffCondition_2
  hMap_74 : TopologicalSpaceAddSubmonoid → AddSubmonoidIdealCondition
  hMap_28 : NormedAddCommGroupNormedSpace_13 → PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → fractionRingSubalgebraOpens_2
  hMap_17 : ContDiffAtCondition_3 → SubmonoidModelCondition_4 → CompletionMatrixCondition → AddSubmonoidIsHomogeneousCondition → ProjectiveVarietiesCondition_36
  hMap_157 : CompletionMatrixCondition → SubmonoidModelCondition → AddSubmonoidProjectiveVarieties_2 → AddSubmonoidIsHomogeneousCondition → ElimGtCondition → ProjectiveVarietiesMatrixCondition
  hMap_78 : CompletionMatrixCondition → SubmonoidModelCondition_2 → GeneralPositionContinuousAtCondition → AnalyticAtMatrixGramCondition → AddSubmonoidProjectiveVarieties_2 → AddSubmonoidIsHomogeneousCondition → AddSubmonoidProjectiveVarieties_4 → AddSubmonoidCoeffCondition_2 → ProjectiveVarietiesMatrixCondition → ProjectiveVarietiesCondition_30
  hMap_23 : CompletionMatrixCondition_2 → PosDefMatrixCondition → AddSubmonoidProjectiveVarieties_2 → AddSubmonoidIsHomogeneousCondition → AddSubmonoidIdealCondition → fractionRingSubalgebraOpens_2 → ProjectiveVarietiesCondition_51
  sourceInProof_2 : NormedAddCommGroupNormedSpace_13

theorem SubmoduleZModSourceData_2.mvPolynomialIsHomogeneous_2 (R : SubmoduleZModSourceData_2) (ge : ContDiffAtCondition_3) (hg : GeneralPositionContinuousAtCondition) (injectiveIdentity : AnalyticAtMatrixGramCondition) (om : SubmonoidModelCondition_4)
    (of : CompletionMatrixCondition) (sumMemMulCommMem : SubmonoidModelCondition_2) (cardFactorial_24 : SubmonoidModelCondition) (addBoundMinpolyIdentity : CompletionMatrixCondition_2) : ProjectiveVarieties.ProjectiveVarietiesCondition_4 1 0 := by
  intro N n d J _
  have hMap_291 := R.sourceInProof_2
  have co := R.NumberFieldValuationCondition_3 hMap_291
  have valuationLtOne_3 := R.aLeCard hMap_291 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight
  have polynomialMvPolynomial_3 := R.submoduleZMod_5 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight co
  have cl := R.hMap_16 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix
  obtain ⟨θ, hθ⟩ := R.hMap_17 ge om of polynomialMvPolynomial_3 n N d J
  obtain ⟨c, hc⟩ := R.hMap_78 of sumMemMulCommMem hg injectiveIdentity valuationLtOne_3 polynomialMvPolynomial_3 (R.hMap_33 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight co polynomialMvPolynomial_3 (R.hMap_52 R.injectiveNeSubmatrix cl)) (R.hMap_43 R.xNeZeroIsHomogeneousXNotMem (R.hMap_24 R.xNeZeroIsHomogeneousXNotMem))
    (R.hMap_157 of cardFactorial_24 valuationLtOne_3 polynomialMvPolynomial_3 (R.hMap_20 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix co polynomialMvPolynomial_3 (R.hMap_29 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight R.sourceInProof_5 R.sourceInProof) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.hMap_23 addBoundMinpolyIdentity R.xNeZeroIsHomogeneousXNotMem valuationLtOne_3 polynomialMvPolynomial_3 (R.hMap_74 R.injectiveNeSubmatrix) (R.hMap_28 hMap_291 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight) n N d J θ hθ⟩

end ProjectiveVarieties.Hodge
