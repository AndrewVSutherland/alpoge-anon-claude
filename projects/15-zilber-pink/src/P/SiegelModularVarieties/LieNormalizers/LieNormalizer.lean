import P.SiegelModularVarieties.LieNormalizers.ClsToC
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev subringInProof_9 (g r : ℕ) (R : Type) := Matrix (idealMvPowerSeries_2 g) (Fin r) R
abbrev subalgebraInProof_3 (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def e3Impl (g r : ℕ) : idealMvPowerSeries_2 g ⊕ (Fin r ⊕ Fin r) ≃ idealMvPowerSeries_2 (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def detEqFromCols (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (v' : Matrix (Fin r) (idealMvPowerSeries_2 g) R) (S c d : subalgebraInProof_3 r R) : matrixSymplecticGroup (g + r) R :=
  reindex (e3Impl g r) (e3Impl g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def analyticAtIdentity (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) : matrixSymplecticGroup (g + r) R :=
  detEqFromCols a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def bkImpl (p q : subringInProof_9 g r R) : subalgebraInProof_3 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def mulMembership (γ : matrixSymplecticGroup g R) (b : subringInProof_9 g r R) (c : subalgebraInProof_3 r R) : matrixSymplecticGroup (g + r) R :=
  detEqFromCols γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def submoduleMatrix_6 (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def matrixInProof_12 {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def matrixInProof_4 {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def mvPolynomialEqAeval (τ : Pt g) (v : subringInProof_9 g r ℝ) (s : Pt r) : Pt (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (matrixInProof_36 τ * matrixInProof_12 v) (matrixInProof_36 τ * matrixInProof_12 v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((matrixInProof_12 v.toRows₂)ᵀ * (matrixInProof_36 τ * matrixInProof_12 v) + (matrixInProof_36 τ * matrixInProof_12 v)ᵀ * matrixInProof_12 v.toRows₂)))
def zzImpl (T : Pt (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def morGt (T : Pt (g + r)) : subringInProof_9 g r ℝ :=
  fromRows ((zzImpl T).map re - (rankLeMinpoly T).map re * (((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im))
    (-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im))
def ssImpl (T : Pt (g + r)) : Pt r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((matrixInProof_12 (morGt T).toRows₂)ᵀ * zzImpl T + (zzImpl T)ᵀ * matrixInProof_12 (morGt T).toRows₂)
def mapMatrixIdentity_2 (α : matrixSymplecticGroup (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def valuationBound_7 (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | analyticAtIdentity 0 a (0 : subringInProof_9 g r ℚ) 0 ∈ 𝔩}
def valuationEqOne_3 (𝔩 : Lie (g + r)) : Submodule ℚ (subringInProof_9 g r ℚ) := Submodule.span ℚ {v | analyticAtIdentity 0 0 v 0 ∈ 𝔩}
def subInProof_7 (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℚ) S ∈ 𝔩}
def submatrixIdentity_2 (g r : ℕ) : matrixSymplecticGroup (g + r) ℚ := analyticAtIdentity 1 0 (0 : subringInProof_9 g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity c a v S}
def ConstVarSaturationData (𝔥 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) : Prop := MatrixMatrixCondition 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, bkImpl v v' ∈ L
def evalEqCoeff {G : ℕ} (𝔩 : Lie G) (T : Pt G) : Submodule ℂ (Pt G) :=
  Submodule.span ℂ ((fun A => matrixInProof_36 T * toC A * matrixInProof_37 T) '' (𝔩 : Set (matrixSymplecticGroup G ℚ)))
def MorGtSubmoduleCondition (c : ℝ) (T : Pt (g + r)) : Prop :=
  T ∈ detEqUniv g r ∧ MatrixIsSymmHermiteHermiteData c (rankLeMinpoly T) ∧ (∀ i j, |morGt T i j| ≤ 1) ∧ ∀ i j, |(ssImpl T i j).re| ≤ 1
def SubmoduleSpanCondition {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure LieMinpolyIdentityIsOpenData (𝔩 : Lie (g + r)) (T : Pt (g + r)) (D : Set (Fin (minpolyIdentity 𝔩 T) → ℂ))
    (Φ : (Fin (minpolyIdentity 𝔩 T) → ℂ) → Pt (g + r)) (Ξ : Fin (minpolyIdentity 𝔩 T) → Pt (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = submoduleSubmodule 𝔩 T
  analyticAtGtPolynomial : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : Pt (g + r), k.det ≠ 0 ∧ matrixInProof_37 (Φ w) * k = vEqZero T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : Pt (g + r), Δ ∈ evalEqCoeff 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, SubSubmoduleCondition 𝔨 T → ∃ U : Submodule ℂ (Fin (minpolyIdentity 𝔩 T) → ℂ), Module.finrank ℂ U = minpolyIdentity (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ submoduleSubmodule 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ evalEqCoeff 𝔨 T ↔ y ∈ U
def rootMultiplicityEqD {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : matrixSymplecticGroup (g₁ + r₁) R) (B : matrixSymplecticGroup (g + r) R) : matrixSymplecticGroup ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((elimBoxEq g₁ r₁ g r).sumCongr (elimBoxEq g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : Pt (g + r)) : Pt (g + r') :=
  mvPolynomialEqAeval (rankLeMinpoly T) (morGt T * matrixInProof_4 D) ((matrixInProof_12 (matrixInProof_4 D))ᵀ * ssImpl T * matrixInProof_12 (matrixInProof_4 D))
def natDegreeNeEval_2 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, analyticAtIdentity c a v S ∈ 𝔩 ∧ A = analyticAtIdentity c a (v * D) (Dᵀ * S * D)}

def SubringSubalgebraCondition : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R),
    analyticAtIdentity c a v S + t • analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ coeffMembership (analyticAtIdentity c a v S) = a ∧
    (bkImpl v v').IsSymm ∧ (SubringIsHomogeneousOneData a → SubringIsHomogeneousOneData a' → analyticAtIdentity c a v S * analyticAtIdentity c' a' v' S' - analyticAtIdentity c' a' v' S' * analyticAtIdentity c a v S =
      analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : matrixSymplecticGroup (g + r) R) (c : R), (SubringIsHomogeneousOneData A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ detNeAlgebraMap g 𝔲 ↔ ∃ S ∈ 𝔲, A = analyticAtIdentity 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (subringInProof_9 g r ℚ)) L, ConstVarSaturationData 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = analyticAtIdentity c a v S) ∧
    valuationBound_7 (mk ε 𝔥 B L) = 𝔥 ∧ valuationEqOne_3 (mk ε 𝔥 B L) = B ∧ subInProof_7 (mk ε 𝔥 B L) = L
def CharZeroSymplecticGroupCondition : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : matrixSymplecticGroup (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = mulMembership γ b c) ∧ mulMembership 1 (0 : subringInProof_9 g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : subringInProof_9 g r R) c, coeffMembership (mulMembership γ b c) = γ ∧
      (∀ γ' b' c', mulMembership γ b c * mulMembership γ' b' c' = mulMembership (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • bkImpl b (γ * b'))) ∧
      ∀ t a v S, SubringIsHomogeneousOneData a → mulMembership γ b c * analyticAtIdentity t a v S = analyticAtIdentity t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + bkImpl b (γ * v) - (2 : R)⁻¹ • bkImpl b (γ * a * γ⁻¹ * b) + (2 * t) • c) * mulMembership γ b c) ∧
  (∃ P : Subgroup (submoduleAddSubmonoid (g + r)), ∀ γ, γ ∈ P ↔ baseVarInProof γ) ∧
  (∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → mapMatrixIdentity_2 (derivationInProof γ.1) ∧ ∃ (γ₀ : submoduleAddSubmonoid g) (b : subringInProof_9 g r ℤ) (c : subalgebraInProof_3 r ℤ), γ₀.1 = coeffMembership γ.1 ∧
    derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : submoduleAddSubmonoid g) (b : subringInProof_9 g r ℤ) (x : subalgebraInProof_3 r ℝ), x.IsSymm → ∃ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ ∧ ∃ c : subalgebraInProof_3 r ℚ,
    derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def MorGtIsSymmCondition : Prop := ∀ g r, (∀ T ∈ detEqUniv g r, mvPolynomialEqAeval (rankLeMinpoly T) (morGt T) (ssImpl T) = T ∧ (ssImpl T).IsSymm ∧
    (T ∈ pNeEval (g + r) ↔ ((ssImpl T).map im).PosDef) ∧ ∀ S, T + distBound_6 g S = mvPolynomialEqAeval (rankLeMinpoly T) (morGt T) (ssImpl T + S)) ∧
  (∀ τ ∈ pNeEval g, ∀ (v : subringInProof_9 g r ℝ) s, s.IsSymm → mvPolynomialEqAeval τ v s ∈ detEqUniv g r ∧ rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ ∧ morGt (mvPolynomialEqAeval τ v s) = v ∧
    ssImpl (mvPolynomialEqAeval τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → castToBlocks (mulMembership γ b c) (mvPolynomialEqAeval τ v s) =
      mvPolynomialEqAeval (castToBlocks γ τ) (toR γ * v + matrixInProof_4 b) (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * v)))) ∧
  (∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ T, (den γ.1 T).det = (den (coeffMembership γ.1) (rankLeMinpoly T)).det) ∧
  ContinuousOn morGt (detEqUniv g r) ∧ ContinuousOn ssImpl (detEqUniv g r) ∧
  (Continuous fun p : Pt g × subringInProof_9 g r ℝ × Pt r => mvPolynomialEqAeval p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) → ∀ T ∈ detEqUniv g r, ∃ γ, baseVarInProof γ ∧ MorGtSubmoduleCondition c (arithmeticActionImpl γ.1 T)
def DetMatrixCondition : Prop := ∀ g r, ∀ T ∈ detEqUniv g r, (vEqZero T).det ≠ 0 ∧ (∀ A, FromRowsStarCondition T A ↔ A = grImpl T) ∧
  grImpl T = analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) (I • matrixInProof_12 (morGt T) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * morGt T))
    ((2 * I) • ssImpl T - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (morGt T) (ofRealIdentity (rankLeMinpoly T) * morGt T))) ∧
  ∀ α, mapMatrixIdentity_2 α → castToBlocks α T ∈ detEqUniv g r ∧ grImpl (castToBlocks α T) = toC α * grImpl T * (toC α)⁻¹ ∧
    ∀ β, mapMatrixIdentity_2 β → castToBlocks (β * α) T = castToBlocks β (castToBlocks α T)
def LieIntegralBoundCondition : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), integralBound (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, integralBound 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ LowLieCondition A) ∧ ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔭 T ∧ submoduleSubmodule 𝔭 T = detEqUniv g r ∧
    minpolyIdentity 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition (subDep T) T ∧ (∀ 𝔥, grImpl T ∈ integralBound 𝔥 → subDep T ≤ 𝔥) ∧ (∀ 𝔥, IntegralIdentityLogCondition 𝔥 T → SubSubmoduleCondition 𝔥 T ∧ submoduleSubmodule 𝔥 T = submoduleSpanInProof_5 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, LowLieCondition A) → (SubSubmoduleCondition 𝔩 T ↔ subDep T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ submoduleSpanInProof_5 𝔥 → ∃ lieInProof_140, IntegralIdentityLogCondition lieInProof_140 T ∧ submoduleSpanInProof_5 lieInProof_140 = submoduleSpanInProof_5 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → IntegralIdentityLogCondition (lieInProof_2 𝔲 T) T ∧ SubSubmoduleCondition (detNeAlgebraMap g 𝔲) T ∧ minpolyIdentity (detNeAlgebraMap g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      submoduleSubmodule (detNeAlgebraMap g 𝔲) T = {T' | ∃ S ∈ submoduleMatrix_6 ℂ 𝔲, T' = T + distBound_6 g S}
def SubDerivationCondition : Prop := ∀ g r (α : matrixSymplecticGroup (g + r) ℚ), mapMatrixIdentity_2 α → mapMatrixIdentity_2 α⁻¹ ∧ (∀ 𝔲 : Sub r, numberFieldHeight α (detNeAlgebraMap g 𝔲) (detNeAlgebraMap g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ detEqUniv g r, numberFieldHeight α (lieInProof_2 𝔲 T) (lieInProof_2 𝔲 (castToBlocks α T))) ∧ ∀ 𝔩 lieInProof_138, numberFieldHeight α 𝔩 lieInProof_138 →
    (∀ γ : submoduleAddSubmonoid (g + r), α = derivationInProof γ.1 → ∀ N, TotalDegreeCondition 𝔩 N → TotalDegreeCondition lieInProof_138 N) ∧ (∀ A, A ∈ sMemEval 𝔩 → (∀ B ∈ 𝔩, LowLieCondition B) → α * A * α⁻¹ ∈ sMemEval lieInProof_138) ∧
    ∀ T ∈ detEqUniv g r, (SubSubmoduleCondition 𝔩 T → SubSubmoduleCondition lieInProof_138 (castToBlocks α T)) ∧ (IntegralIdentityLogCondition 𝔩 T → IntegralIdentityLogCondition lieInProof_138 (castToBlocks α T)) ∧
      castToBlocks α '' submoduleSubmodule 𝔩 T = submoduleSubmodule lieInProof_138 (castToBlocks α T) ∧ minpolyIdentity lieInProof_138 (castToBlocks α T) = minpolyIdentity 𝔩 T
def IsSymmSubDepCondition : Prop := ∀ g r, ∀ T ∈ detEqUniv g r, (∃ v₀ s₀, s₀.IsSymm ∧ submatrixIdentity_2 g r ∈ subDep (castToBlocks (mulMembership 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, ConstVarSaturationData 𝔥 B L → (IntegralIdentityLogCondition (mk true 𝔥 B L) T ↔ SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T) ∧ morGt T ∈ submoduleMatrix_6 ℝ B ∧ ssImpl T ∈ submoduleMatrix_6 ℂ L) ∧
    (SubSubmoduleCondition (mk false 𝔥 B L) T ↔ SiegelModularVarieties.SubSubmoduleCondition 𝔥 (rankLeMinpoly T) ∧ (∀ b ∈ B, ofRealIdentity (rankLeMinpoly T) * matrixInProof_4 b ∈ submoduleMatrix_6 ℝ B ∧ bkImpl (morGt T) (matrixInProof_4 b) ∈ submoduleMatrix_6 ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * morGt T ∈ submoduleMatrix_6 ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, LowLieCondition A) → submatrixIdentity_2 g r ∈ 𝔩.normalizer → ConstVarSaturationData (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) ∧
    mk false (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) ≤ 𝔩 ∧ (submatrixIdentity_2 g r ∈ 𝔩 → 𝔩 = mk true (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩)) ∧
    (SubSubmoduleCondition 𝔩 T → SubSubmoduleCondition (mk false (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩)) T ∧
      submoduleSubmodule 𝔩 T = {T' ∈ detEqUniv g r | rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule (valuationBound_7 𝔩) (rankLeMinpoly T) ∧ morGt T' - morGt T ∈ submoduleMatrix_6 ℝ (valuationEqOne_3 𝔩) ∧
        ssImpl T' - ssImpl T ∈ submoduleMatrix_6 ℂ (subInProof_7 𝔩)} ∧
      2 * minpolyIdentity 𝔩 T = 2 * SiegelModularVarieties.minpolyIdentity (valuationBound_7 𝔩) (rankLeMinpoly T) + Module.finrank ℚ (valuationEqOne_3 𝔩) + 2 * Module.finrank ℚ (subInProof_7 𝔩))) ∧
  (submatrixIdentity_2 g r ∈ subDep T → valuationBound_7 (subDep T) = SiegelModularVarieties.subDep (rankLeMinpoly T))
def LieSubmoduleSubmoduleCondition_7 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, SubSubmoduleCondition 𝔩 T → ∃ D Φ Ξ, LieMinpolyIdentityIsOpenData 𝔩 T D Φ Ξ
def LieSubmoduleSubmoduleCondition_4 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, SubSubmoduleCondition 𝔩 T → T ∈ submoduleSubmodule 𝔩 T ∧
  (∀ T' ∈ submoduleSubmodule 𝔩 T, SubSubmoduleCondition 𝔩 T' ∧ submoduleSubmodule 𝔩 T' = submoduleSubmodule 𝔩 T ∧ minpolyIdentity 𝔩 T' = minpolyIdentity 𝔩 T) ∧
  (∀ T' ∈ detEqUniv g r, T' ∈ closure (submoduleSubmodule 𝔩 T) → T' ∈ submoduleSubmodule 𝔩 T) ∧
  (∀ 𝔨, SubSubmoduleCondition 𝔨 T → SubSubmoduleCondition (𝔩 ⊓ 𝔨) T ∧ submoduleSubmodule (𝔩 ⊓ 𝔨) T = submoduleSubmodule 𝔩 T ∩ submoduleSubmodule 𝔨 T ∧ evalEqCoeff (𝔩 ⊓ 𝔨) T = evalEqCoeff 𝔩 T ⊓ evalEqCoeff 𝔨 T ∧
    (submoduleSubmodule 𝔩 T ⊆ submoduleSubmodule 𝔨 T ↔ minpolyIdentity 𝔩 T ≤ minpolyIdentity (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → SubSubmoduleCondition (𝔩 ⊔ 𝔨) T ∧
      minpolyIdentity (𝔩 ⊔ 𝔨) T + minpolyIdentity (𝔩 ⊓ 𝔨) T = minpolyIdentity 𝔩 T + minpolyIdentity 𝔨 T)) ∧
  (∀ S : subalgebraInProof_3 r ℚ, distBound_6 g (matrixInProof_12 (matrixInProof_4 S)) ∈ evalEqCoeff 𝔩 T → analyticAtIdentity 0 0 0 S ∈ 𝔩)
def IsOpenIsConnectedCondition_5 : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → Pt (g + r))
  (𝒳 : Set (Set (Pt (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, SubSubmoduleCondition 𝔩 T ∧ X = submoduleSubmodule 𝔩 T) → β '' D ⊆ detEqUniv g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def LieCondition : Prop := ∀ g₁ r₁ g r, (∀ (s : Pt (g₁ + r₁)) (T : Pt (g + r)),
    (boundedDegreeMembership s T ∈ detEqUniv _ _ ↔ s ∈ detEqUniv g₁ r₁ ∧ T ∈ detEqUniv g r) ∧ (∀ c, MorGtSubmoduleCondition c s → MorGtSubmoduleCondition c T → MorGtSubmoduleCondition c (boundedDegreeMembership s T)) ∧
    (boundedDegreeMembership s T ∈ detEqUniv _ _ → grImpl (boundedDegreeMembership s T) = rootMultiplicityEqD (grImpl s) (grImpl T))) ∧
  (∀ (γ₁ : submoduleAddSubmonoid (g₁ + r₁)) (γ : submoduleAddSubmonoid (g + r)), baseVarInProof γ₁ → baseVarInProof γ → ∃ δ, baseVarInProof δ ∧ δ.1 = rootMultiplicityEqD γ₁.1 γ.1 ∧
    ∀ s ∈ detEqUniv g₁ r₁, ∀ T ∈ detEqUniv g r, arithmeticActionImpl δ.1 (boundedDegreeMembership s T) = boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl γ.1 T)) ∧
  (∀ 𝔥 (s : Pt (g₁ + r₁)) (T : Pt (g + r)), IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T) → ∃ 𝔨, SubSubmoduleCondition 𝔨 T ∧
    submoduleSubmodule 𝔨 T = {T' | IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T')} ∧ ∀ Δ, Δ ∈ evalEqCoeff 𝔨 T ↔ boundedDegreeMembership 0 Δ ∈ evalEqCoeff 𝔥 (boundedDegreeMembership s T)) ∧
  ∀ 𝔮 𝔟 lieInProof_139 : Lie (g + r), (∀ A ∈ 𝔮, LowLieCondition A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → lieInProof_139 ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, IntegralIdentityLogCondition 𝔥 X ↔ ∃ T T', X = boundedDegreeMembership T T' ∧ IntegralIdentityLogCondition 𝔮 T ∧ IntegralIdentityLogCondition lieInProof_139 T' ∧ T' ∈ submoduleSubmodule 𝔟 T
def MatrixPullCondition : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ detEqUniv g r, pull D T ∈ detEqUniv g r' ∧
    subDep (pull D T) = natDegreeNeEval_2 D (subDep T) ∧ zzImpl (pull D T) = zzImpl T * matrixInProof_12 (matrixInProof_4 D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (matrixInProof_12 (matrixInProof_4 D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * matrixInProof_12 (matrixInProof_4 D) ∧
    ∀ 𝔩, SubSubmoduleCondition 𝔩 T → SubSubmoduleCondition (natDegreeNeEval_2 D 𝔩) (pull D T) ∧ pull D '' submoduleSubmodule 𝔩 T = submoduleSubmodule (natDegreeNeEval_2 D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, detNeAlgebraMap g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        minpolyIdentity (natDegreeNeEval_2 D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ minpolyIdentity 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, LowLieCondition A) → ∀ A, A ∈ natDegreeNeEval_2 D 𝔩 ↔ ∃ c a v S, analyticAtIdentity c a v S ∈ 𝔩 ∧ A = analyticAtIdentity c a (v * D) (Dᵀ * S * D)

def SubmoduleSpanCondition_6 : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def submoduleFrame_5 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → SubSubmoduleCondition 𝔩 T → TotalDegreeCondition 𝔩 N →
  ∃ (q : ℕ) (v₀ : subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (lieInProof_138 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) lieInProof_138 𝔩 ∧ submatrixIdentity_2 g r ∈ lieInProof_138.normalizer ∧
    (IntegralIdentityLogCondition 𝔩 T → submatrixIdentity_2 g r ∈ lieInProof_138) ∧ SubmoduleSpanCondition (valuationBound_7 lieInProof_138).toSubmodule ((N + 2) ^ e) ∧ SubmoduleSpanCondition (valuationEqOne_3 lieInProof_138) ((N + 2) ^ e) ∧
    SubmoduleSpanCondition (subInProof_7 lieInProof_138) ((N + 2) ^ e)
def LieSubmoduleSubmoduleCondition_2 : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, TotalDegreeCondition 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, MorGtSubmoduleCondition c T → TotalDegreeCondition 𝔩 N →
    (IntegralIdentityLogCondition 𝔩 T → 𝔩 ∈ 𝒩) ∧ (SubSubmoduleCondition 𝔩 T → ∃ lieInProof_138 ∈ 𝒩, lieInProof_138 ≤ 𝔩 ∧ SubSubmoduleCondition lieInProof_138 T ∧ submoduleSubmodule lieInProof_138 T = submoduleSubmodule 𝔩 T ∧ ∀ 𝔲, detNeAlgebraMap g 𝔲 ≤ 𝔩 → detNeAlgebraMap g 𝔲 ≤ lieInProof_138)) ∧
  ∀ (Γ : Subgroup (submoduleAddSubmonoid (g + r))) 𝔥 T, (∀ γ ∈ Γ, baseVarInProof γ) → IntegralIdentityLogCondition 𝔥 T →
    ∀ T' ∈ detEqUniv g r, T' ∈ closure (fixedFieldMemIcc Γ (submoduleSubmodule 𝔥 T)) → T' ∈ fixedFieldMemIcc Γ (submoduleSubmodule 𝔥 T)
def powerSeries : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ → ∃ τ' ∈ SiegelModularVarieties.submoduleSubmodule 𝔫 τ, ofRealIdentity τ' * toR t = toR t * ofRealIdentity τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → ofRealIdentity τ' * toR A = toR A * ofRealIdentity τ'
def LieSubCondition : Prop := ∀ g r (𝔮 𝔟 lieInProof_139 : Lie (g + r)) (𝔲 subInProof_23 : Sub r) a a', LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 → detNeAlgebraMap g 𝔲 ≤ 𝔟 → IntegralIdentityLogCondition 𝔮 a →
  a' ∈ submoduleSubmodule 𝔟 a → IntegralIdentityLogCondition lieInProof_139 a' →
    minpolyIdentity (lieInProof_2 subInProof_23 a') a' + minpolyIdentity (𝔟 ⊓ lieInProof_2 𝔲 a) a = minpolyIdentity (lieInProof_2 𝔲 a) a + Module.finrank ℚ subInProof_23 ∧
    minpolyIdentity lieInProof_139 a' + minpolyIdentity 𝔟 a = minpolyIdentity 𝔮 a + Module.finrank ℚ subInProof_23 ∧ submoduleSubmodule 𝔟 a ∩ submoduleSubmodule lieInProof_139 a' = submoduleSubmodule (detNeAlgebraMap g subInProof_23) a'
end OptimalSubvarieties
