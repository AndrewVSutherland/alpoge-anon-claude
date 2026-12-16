import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

variable {n : ℕ}

def toPDet (a : ℕ) {Z : submonoidInProof_2 n} (Γ : Z.M → ℂ) (c : EtaleCoordinates n Z.M) (y : E n) : ℂ := (arithmeticEqMvPolynomial (toP c y)).det ^ a * Γ (c.symm y)

def EtaleCoordinatesSourceCondition_2 (a : ℕ) (Z : submonoidInProof_2 n) (Γ : Z.M → ℂ) : Prop :=
  0 < a ∧ ∀ x, Γ x ≠ 0 ∧ ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition c ∧ x ∈ c.source ∧ AnalyticAtCondition_2 (toPDet a Γ c) (c x)

def mvPolynomialInProof_6 {Y Z : submonoidInProof_2 n} (π : Y.M → Z.M) (c' : EtaleCoordinates n Y.M) (c : EtaleCoordinates n Z.M) : Prop :=
  ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y)

structure ChartMvPolynomialChartAtSourceData (a : ℕ) (Z : submonoidInProof_2 n) (Γ : Z.M → ℂ) (Y : submonoidInProof_2 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ) : Prop where
  inrGt_2 : EtaleCoordinatesSourceCondition_2 a Z Γ
  chartImpl : ∀ y : Y.M, mvPolynomialInProof_6 π (chartAt (E n) y) (chartAt (E n) (π y))
  g : ∀ y, Y.g y = Z.g (π y)
  top : PosTopCardEventuallyCurryIffData (n := n) Ω
  pow : ∀ y, Ω y ^ a = Γ (π y)
  bij : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ

def EtaleCoordinatesSourceCondition_4 (a : ℕ) {Z₀ Z : submonoidInProof_2 n} (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ ρ : Z₀.M → ℂ, ∀ x,
  ρ x ^ a * Γ₀ x = Γ (Φ x) ∧ ∃ (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M), SourceChartAtCondition c₀ ∧ SourceChartAtCondition c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt (fun x' => (arithmeticEqMvPolynomial (toP c (c (Φ x')))).det * ρ x' / (arithmeticEqMvPolynomial (toP c₀ (c₀ x'))).det) x

def ContDiffAtSourceCondition (Z : submonoidInProof_2 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W θ, ∃ φ : E n → ℂ, AbsoluteValueCastCondition μ c W x ∧
  ContDiffAtCondition (pullToP Z.g c) θ (c x) ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, isPullbackSpec k φ y = ∑ j, W y j * pullToP Z.g c y j k
def SourceContDiffAtCondition (Z : submonoidInProof_2 n) (μ : Z.M → E n →L[ℝ] E n) : Prop := ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, SourceChartAtCondition c → x ∈ c.source →
  AbsoluteValueCastCondition μ c (chartAtEtaleCoordinates w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧
    ∀ k, isPullbackSpec k (f ∘ c.symm) (c x) = ∑ j, chartAtEtaleCoordinates w c (c x) j * pullToP Z.g c (c x) j k

def SubmonoidCondition_4 (p : ∀ (n _a : ℕ) (Z : submonoidInProof_2 n) (complexInProof_36 : Z.M → ℂ) (Y : submonoidInProof_2 n) (hMap_292 : Y.M → Z.M) (complexInProof_37 : Y.M → ℂ), Prop) : Prop :=
  ∀ (n a : ℕ) (Z : submonoidInProof_2 n) (Γ : Z.M → ℂ) (Y : submonoidInProof_2 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), ChartMvPolynomialChartAtSourceData a Z Γ Y π Ω → p n a Z Γ Y π Ω

def EtaleCoordinatesSourceCondition_3 : Prop := ∀ (n a : ℕ) (Z : submonoidInProof_2 n) (Γ : Z.M → ℂ), EtaleCoordinatesSourceCondition_2 a Z Γ →
  (∀ (c : EtaleCoordinates n Z.M) x, SourceChartAtCondition c → x ∈ c.source → AnalyticAtCondition_2 (toPDet a Γ c) (c x) ∧ toPDet a Γ c (c x) ≠ 0 ∧
    (∀ c' : EtaleCoordinates n Z.M, SourceChartAtCondition c' → x ∈ c'.source → (arithmeticEqMvPolynomial (toP c (c x))).det = (arithmeticEqMvPolynomial (toP c' (c' x))).det *
      (arithmeticEqMvPolynomial (algebraicIndependentEqZero c c' (c x))).det ∧ AnalyticAtCondition_2 (fun y => (arithmeticEqMvPolynomial (algebraicIndependentEqZero c c' y)).det) (c x)) ∧
    ∀ ζ, ζ ^ a = toPDet a Γ c (c x) → ∃ r : E n → ℂ, r (c x) = ζ ∧ AnalyticAtCondition_2 r (c x) ∧ ∀ᶠ y in 𝓝 (c x), r y ^ a = toPDet a Γ c y) ∧
  ∀ Γ', EtaleCoordinatesSourceCondition_2 a Z Γ' → IsLocallyConstant fun x => Γ' x / Γ x

def SubmonoidCondition_3 : Prop := ∀ (n a : ℕ) (Z : submonoidInProof_2 n) (Γ : Z.M → ℂ), EtaleCoordinatesSourceCondition_2 a Z Γ →
  ∃ (Y : submonoidInProof_2 n) (π : Y.M → Z.M) (Ω : Y.M → ℂ), ChartMvPolynomialChartAtSourceData a Z Γ Y π Ω

def ContinuousSurjectiveCondition : Prop := SubmonoidCondition_4 fun n a Z _ Y π _ => Continuous π ∧ Function.Surjective π ∧
  (∀ (c : EtaleCoordinates n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ mvPolynomialInProof_6 π c' c) ∧
  (∀ c' (c : EtaleCoordinates n Z.M), mvPolynomialInProof_6 π c' c → (SourceChartAtCondition c → SourceChartAtCondition c') ∧
    (∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ chartAtInProof c' z = chartAtInProof c z) ∧
    ∀ μ W, ∀ y ∈ c'.source, AbsoluteValueCastCondition μ c W (π y) → AbsoluteValueCastCondition (μ ∘ π) c' W y) ∧
  (∀ μ : Z.M → E n →L[ℝ] E n, (ModelCondition_2 μ → ModelCondition_2 (μ ∘ π)) ∧ (ModelCondition_3 μ → ModelCondition_3 (μ ∘ π)) ∧ (ContDiffAtSourceCondition Z μ → ContDiffAtSourceCondition Y (μ ∘ π))) ∧
  ∀ (c : EtaleCoordinates n Z.M), ∀ x ∈ c.source, ∃ c' : Fin a → EtaleCoordinates n Y.M, (∀ i, mvPolynomialInProof_6 π (c' i) c) ∧ ∀ᶠ z in 𝓝 (c x),
    (∀ i, z ∈ (c' i).target) ∧ Set.BijOn (fun i => (c' i).symm z) Set.univ (π ⁻¹' {c.symm z})

def SubmonoidConditionSubmonoidCondition_3 : Prop := SubmonoidCondition_4 fun n a Z Γ Y π _ => ∀ (Z₀ : submonoidInProof_2 n) Γ₀ (Y₀ : submonoidInProof_2 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M),
  ChartMvPolynomialChartAtSourceData a Z₀ Γ₀ Y₀ π₀ Ω₀ → EtaleCoordinatesSourceCondition_4 a Γ₀ Γ Φ → ∃ Ψ : Y₀.M ≃ₜ Y.M, ∀ y, π (Ψ y) = Φ (π₀ y)
def SubmonoidConditionSubmonoidCondition_2 : Prop := SubmonoidCondition_4 fun n a Z _ Y π _ => ∀ (Z₀ : submonoidInProof_2 n) Γ₀ (Y₀ : submonoidInProof_2 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M),
  ChartMvPolynomialChartAtSourceData a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ y, π (Ψ y) = Φ (π₀ y)) → (ChartAtCondition Φ → ChartAtCondition Ψ) ∧ (ArithmeticAbelianHeightsCondition_10 Φ → ArithmeticAbelianHeightsCondition_10 Ψ) ∧
    ∀ μ μ₀, (∀ x, ∃ c W, AbsoluteValueCastCondition μ c W (Φ x) ∧ AbsoluteValueCastCondition μ₀ (pNeNatDegree_2 Φ c) W x) →
      ∀ y, ∃ c W, AbsoluteValueCastCondition (μ ∘ π) c W (Ψ y) ∧ AbsoluteValueCastCondition (μ₀ ∘ π₀) (pNeNatDegree_2 Ψ c) W y

def SubmonoidCondition_7 : Prop := ∀ (n a : ℕ) (Z₀ Z : submonoidInProof_2 n) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M), EtaleCoordinatesSourceCondition_2 a Z₀ Γ₀ →
  EtaleCoordinatesSourceCondition_2 a Z Γ → (ChartAtCondition Φ → EtaleCoordinatesSourceCondition_4 a Γ₀ Γ Φ) ∧
    ∀ Γ₀' Γ', EtaleCoordinatesSourceCondition_2 a Z₀ Γ₀' → EtaleCoordinatesSourceCondition_2 a Z Γ' → EtaleCoordinatesSourceCondition_4 a Γ₀' Γ' Φ → EtaleCoordinatesSourceCondition_4 a Γ₀ Γ Φ

def HomeomorphReflCondition : Prop := ∀ n a : ℕ, NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (O : Set B) (Z : B → submonoidInProof_2 n) (s : O)
  (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (Γ : ∀ t, (Z t).M → ℂ), Φ s = Homeomorph.refl _ → (∀ t ∈ O, EtaleCoordinatesSourceCondition_2 a (Z t) (Γ t)) →
  (∀ x, ∃ (D : Set (E n × B)) (c₀ : EtaleCoordinates n (Z s).M) (c : ∀ t : O, EtaleCoordinates n (Z t).M) (φ : E n × B → E n) (F : E n × B → ℂ),
    IsOpen D ∧ D ⊆ c₀.target ×ˢ O ∧ SourceChartAtCondition c₀ ∧ (∀ t, SourceChartAtCondition (c t)) ∧ ContDiffOn ℝ ∞ φ D ∧ ContinuousOn F D ∧
    x ∈ c₀.source ∧ (c₀ x, s.1) ∈ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧
      c t (Φ t (c₀.symm y)) = φ (y, t) ∧ toPDet a (Γ t) (c t) (φ (y, t)) = F (y, t)) →
    ∀ᶠ t in 𝓝 s.1, ∀ ht : t ∈ O, EtaleCoordinatesSourceCondition_4 a (Γ s) (Γ t) (Φ ⟨t, ht⟩)

def IsOpenCondition : Prop := ∀ (n : ℕ) (Z₀ : submonoidInProof_2 n), NormedAddCommGroupNormedSpace_21 fun B _ _ _ => ∀ (O : Set B) (Z : B → submonoidInProof_2 n) Φ μ,
  SubmonoidIsOpenIsOpenChartAtData O Z Z₀ Φ μ ∅ → (∀ (O' : Set B) (h : O' ⊆ O), IsOpen O' → SubmonoidIsOpenIsOpenChartAtData O' Z Z₀ (fun t => Φ ⟨t.1, h t.2⟩) μ ∅) ∧
    ∀ (a : ℕ) Γ₀ (Y₀ : submonoidInProof_2 n) (π₀ : Y₀.M → Z₀.M) Ω₀
    (Γ : ∀ t, (Z t).M → ℂ) (Y : B → submonoidInProof_2 n) (π : ∀ t, (Y t).M → (Z t).M) (Ω : ∀ t, (Y t).M → ℂ)
      (Ψ : ∀ t : O, Y₀.M ≃ₜ (Y t).M), ChartMvPolynomialChartAtSourceData a Z₀ Γ₀ Y₀ π₀ Ω₀ → (∀ t ∈ O, ChartMvPolynomialChartAtSourceData a (Z t) (Γ t) (Y t) (π t) (Ω t)) →
      (∀ (t : O) y, π t (Ψ t y) = Φ t (π₀ y)) → SubmonoidIsOpenIsOpenChartAtData O Y Y₀ Ψ (fun t v => μ t v ∘ π t) ∅

def SubmonoidConditionCondition_5 : Prop := SubmonoidCondition_4 fun _ _ Z _ Y π _ => ∀ μ, SourceContDiffAtCondition Y (μ ∘ π) → SourceContDiffAtCondition Z μ

variable {N : ℕ} {J : Type}

def EtaleCoordinatesEvalCondition (a e : ℕ) (G : J → addSubmonoidInProof N) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → addSubmonoidInProof N) {Z : submonoidInProof_2 n} (ε : Z.M → FlipCondition N)
    (Γ : Z.M → ℂ) : Prop := ∀ (c : EtaleCoordinates n Z.M) p x, SourceChartAtCondition c → IdealIndRenameBindData G ε c p x →
  (∃ l S, eval (p (c x)) (γ l S) ≠ 0) ∧ ∀ l S, toPDet a Γ c (c x) * eval (p (c x)) (γ l S) = p (c x) l ^ e *
    ∏ t, (Matrix.of fun i j => (Fin.cons (p (c x)) (natAbsEqFactorial p (c x)) : Fin (n + 1) → E N) i (S t j)).det

def AddSubmonoidIdealCondition_2 : Prop := ∀ (n N d a e : ℕ) (J : Type) (G : J → addSubmonoidInProof N) (Z : submonoidInProof_2 n) (ε : Z.M → FlipCondition N) γ, 0 < a → AddSubmonoidFormIsHomogeneousData d G Z ε →
  IsHomogeneousEvalCondition n a 0 e (Ideal.span (Set.range G)) γ → ∃ Γ : Z.M → ℂ, EtaleCoordinatesSourceCondition_2 a Z Γ ∧ EtaleCoordinatesEvalCondition a e G γ ε Γ

def IsOpenHomeomorphCondition : Prop := AddSubmonoidProjectiveVarieties_3 fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ (O : Set (E k)) (hs : s ∈ O), IsOpen O ∧ O ⊆ U ∧
  ∃ Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M, Φ ⟨s, hs⟩ = Homeomorph.refl _ ∧
    ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D
def IsOpenSourceCondition : Prop := AddSubmonoidProjectiveVarieties_3 fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, AddSubmonoidEtaleCoordinatesIsOpen G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', SubmonoidIsOpenIsOpenChartAtData O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ → ModelCondition_3 (μ' t v - μ)

def ElimGtCondition_2 : Prop := AddSubmonoidProjectiveVarieties_3 fun n _ k d a b _ _ U G Z ε => b = 0 → ∀ Γ : ∀ t, (Z t).M → ℂ,
  (∀ t ∈ U, EtaleCoordinatesSourceCondition_2 a (Z t) (Γ t)) → ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧ ∃ Φ μ', SubmonoidIsOpenIsOpenChartAtData O Z (Z s) Φ μ' ∅ ∧
    (∀ t ∈ O, ∀ v μ, IsHomogeneousEtaleCoordinates (n := n) d (G t) (elimGt d G t v) (ε t) μ → ModelCondition_3 (μ' t v - μ)) ∧
      ∀ t : O, EtaleCoordinatesSourceCondition_4 a (Γ s) (Γ t) (Φ t)

def AddSubmonoidModelCondition_2 (n d a : ℕ) (θ : AddSubmonoidIsFormCondition N J) : Prop := ∃ (m : ℕ) (𝒢 : NormedAddCommGroupNormedSpaceCond n (Fin m → ℂ)) (Z Y : (J → addSubmonoidInProof N) → submonoidInProof_2 n)
  (ε : ∀ G, (Z G).M → FlipCondition N) (Γ : ∀ G, (Z G).M → ℂ) (π : ∀ G, (Y G).M → (Z G).M) (Ω : ∀ G, (Y G).M → ℂ)
  (K : ∀ G, ModelInProof 𝒢 (Y G)), ∀ G, (∃ (Z' : submonoidInProof_2 n) (ε' : Z'.M → FlipCondition N) (Γ' : Z'.M → ℂ), AddSubmonoidFormIsHomogeneousData d G Z' ε' ∧ EtaleCoordinatesSourceCondition_2 a Z' Γ') →
    AddSubmonoidFormIsHomogeneousData d G (Z G) (ε G) ∧ ChartMvPolynomialChartAtSourceData a (Z G) (Γ G) (Y G) (π G) (Ω G) ∧ ∀ r, (K G).finrankLeMinpoly = r →
      ∃ (b : Fin r → Completion (K G).S) (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier), (K G).P.OrthonormalCondition b ∧
        ∀ ξ μ, IsHomogeneousEtaleCoordinates d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (matrixInProof_100 b ((K G).flipCondition (μ ∘ π G))))

def ProjectiveVarietiesCondition_62 (q : ∀ (_n N _d _a : ℕ) (J : Type) [Fintype J] (matrixInProof_961 : AddSubmonoidIsFormCondition N J), Prop) : Prop :=
  ∀ (n N d a : ℕ) (J : Type) [Fintype J] (θ : AddSubmonoidIsFormCondition N J), 0 < a → AddSubmonoidModelCondition_2 n d a θ → q n N d a J θ

def ProjectiveVarietiesMatrixCondition_3 : Prop := ∀ (n N d a : ℕ) (J : Type), ∃ θ : AddSubmonoidIsFormCondition N J, AddSubmonoidModelCondition_2 n d a θ
def ProjectiveVarietiesMatrixCondition_2 : Prop := ProjectiveVarietiesCondition_62 fun n _ d a _ _ θ => ∀ (k : ℕ) (U : Set (E k)) G, ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a 0 U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ AddSubmonoidMatrixCommCommuteData n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪polynomialMvPolynomial d θ G t v, polynomialMvPolynomial d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪inlIdentity (θ' t v), inlIdentity (θ' t w)⟫_ℂ
def ProjectiveVarietiesCondition_57 : Prop := ProjectiveVarietiesCondition_62 fun n _ d a _ _ θ => ∃ c, ProjectiveVarieties.PosContContinuousOnAnalyticOnNhdData n d a 0 c θ
def ProjectiveVarietiesCondition_55 : Prop := ProjectiveVarietiesCondition_62 fun n _ d a _ _ θ => ConeEvalCondition n d a 0 θ

structure SubmoduleZModSourceData : Prop extends PostCarrier where
  (xNeZeroIsHomogeneousXNotMem : PosDefMatrixCondition) (injectiveNeSubmatrix : TopologicalSpaceAddSubmonoid) (logLeSubmodule : AddSubmonoidProjectiveVarieties) (finitePlaceLeHeight : AddSubmonoidIsOpenCondition) (aLeCard : AddSubmonoidProjectiveVarieties_2) (NumberFieldValuationCondition_3 : EtaleCoordinatesSourceCondition) (submoduleZMod_5 : AddSubmonoidIsHomogeneousCondition)
  (sourceInProof_5 : ContDiffAtDifferentiableAtCondition) (sourceInProof : MetricSpaceTopologicalSpaceCondition) (hMap_16 : AddSubmonoidEtaleCoordinates) (hMap_33 : AddSubmonoidProjectiveVarieties_4) (hMap_43 : AddSubmonoidCoeffCondition_2) (hMap_28 : fractionRingSubalgebraOpens_2) (sourceInProof_2 : NormedAddCommGroupNormedSpace_13)

structure SubmonoidConditionSourceData : Prop extends SubmoduleZModSourceData where
  (uniformPointsIffValuationSubring : SubmonoidCondition_3) (IsOpenConvexCondition : ContinuousSurjectiveCondition) (InlIdentityReprCondition : SubmonoidConditionSubmonoidCondition_3) (IdealMvPolynomialCondition_2 : SubmonoidConditionSubmonoidCondition_2) (hMap_35 : SubmonoidCondition_7) (hMap_51 : IsOpenCondition) (OverIndepCondition : SubmonoidConditionCondition_5)
  (hMap_4 : AddSubmonoidIdealCondition_2) (submonoidCondition_3 : ElimGtCondition_2)

structure SubmoduleSourceData : Prop where
  submoduleInProof_24 : MvPolynomialEvalCondition_2 → EtaleCoordinatesSourceCondition_3
  uniformPointsIffValuationSubring : MvPolynomialEvalCondition_2 → EtaleCoordinatesSourceCondition_3 → SubmonoidCondition_3
  IsOpenConvexCondition : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition
  InlIdentityReprCondition : MvPolynomialEvalCondition_2 → EtaleCoordinatesSourceCondition_3 → ContinuousSurjectiveCondition → SubmonoidConditionSubmonoidCondition_3
  IdealMvPolynomialCondition_2 : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition → SubmonoidConditionSubmonoidCondition_2
  hMap_35 : MvPolynomialEvalCondition_2 → EtaleCoordinatesSourceCondition_3 → SubmonoidCondition_7
  ContainsSpecialLinearCardCondition_7 : MvPolynomialEvalCondition_2 → EtaleCoordinatesSourceCondition_3 → HomeomorphReflCondition
  hMap_51 : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition → SubmonoidConditionSubmonoidCondition_2 → IsOpenCondition
  OverIndepCondition : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition → SubmonoidConditionCondition_5
  hMap_4 : SubmoduleZModSourceData → AddSubmonoidIdealCondition_2
  hMap_6 : SubmoduleZModSourceData → IsOpenHomeomorphCondition
  hMap_26 : SubmoduleZModSourceData → IsOpenSourceCondition
  submonoidCondition_3 : SubmoduleZModSourceData → AddSubmonoidIdealCondition_2 → IsOpenHomeomorphCondition → IsOpenSourceCondition → SubmonoidCondition_7 → HomeomorphReflCondition → IsOpenCondition → ElimGtCondition_2
  hMap_98 : SubmonoidConditionSourceData → ProjectiveVarietiesMatrixCondition_3
  hMap_97 : SubmonoidConditionSourceData → ProjectiveVarietiesMatrixCondition_2
  hMap_82 : SubmonoidConditionSourceData → ProjectiveVarietiesMatrixCondition_2 → ProjectiveVarietiesCondition_57
  hMap_59 : SubmonoidConditionSourceData → ProjectiveVarietiesCondition_55

theorem SubmoduleZModSourceData_2.submoduleZMod_94 (R : SubmoduleZModSourceData_2) (o : PostCarrier) : SubmoduleZModSourceData :=
  have co := R.NumberFieldValuationCondition_3 R.sourceInProof_2
  have polynomialMvPolynomial_3 := R.submoduleZMod_5 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight co
  have cl := R.hMap_16 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix
  ⟨o, R.xNeZeroIsHomogeneousXNotMem, R.injectiveNeSubmatrix, R.logLeSubmodule, R.finitePlaceLeHeight, R.aLeCard R.sourceInProof_2 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight, co, polynomialMvPolynomial_3, R.sourceInProof_5, R.sourceInProof, cl,
    R.hMap_33 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight co polynomialMvPolynomial_3 (R.hMap_52 R.injectiveNeSubmatrix cl), R.hMap_43 R.xNeZeroIsHomogeneousXNotMem (R.hMap_24 R.xNeZeroIsHomogeneousXNotMem), R.hMap_28 R.sourceInProof_2 R.xNeZeroIsHomogeneousXNotMem R.injectiveNeSubmatrix R.logLeSubmodule R.finitePlaceLeHeight, R.sourceInProof_2⟩

theorem SubmoduleSourceData.mvPolynomialIsHomogeneous_2 (R : SubmoduleSourceData) (o : SubmoduleZModSourceData) (a : ℕ) (ha : 0 < a) : ProjectiveVarieties.ProjectiveVarietiesCondition_4 a 0 := by
  intro N n d J _
  have c : MvPolynomialEvalCondition_2 := o.toPostCarrier.toBinaryPolynomialSourceConditionSub.toMvPolynomialEvalCondition_2
  have finsuppStrictBound := R.submoduleInProof_24 c
  have w2Impl := R.IsOpenConvexCondition c
  have valuationMapAddEqOfLtLeftEq := R.hMap_51 c w2Impl (R.IdealMvPolynomialCondition_2 c w2Impl)
  have w : SubmonoidConditionSourceData := ⟨o, R.uniformPointsIffValuationSubring c finsuppStrictBound, w2Impl, R.InlIdentityReprCondition c finsuppStrictBound w2Impl, R.IdealMvPolynomialCondition_2 c w2Impl, R.hMap_35 c finsuppStrictBound, valuationMapAddEqOfLtLeftEq, R.OverIndepCondition c w2Impl, R.hMap_4 o,
    R.submonoidCondition_3 o (R.hMap_4 o) (R.hMap_6 o) (R.hMap_26 o) (R.hMap_35 c finsuppStrictBound) (R.ContainsSpecialLinearCardCondition_7 c finsuppStrictBound) valuationMapAddEqOfLtLeftEq⟩
  obtain ⟨θ, hθ⟩ := R.hMap_98 w n N d a J
  obtain ⟨κ, hκ⟩ := R.hMap_82 w (R.hMap_97 w) n N d a J θ ha hθ
  exact ⟨κ, θ, hκ, R.hMap_59 w n N d a J θ ha hθ⟩

end ProjectiveVarieties.Hodge
