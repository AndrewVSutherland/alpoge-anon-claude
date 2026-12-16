import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev Ox (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def intermediateFieldInProof_9 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def valuationStrictBound_2 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * intermediateFieldInProof_9 τ (x + y)
def ringHomBound (M : ℕ) (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) (c : toLexInProof g M) : ℂ := valuationStrictBound_2 τ (fun i => ((c i : ℕ) : ℝ) / M) y
def detIdentity_2 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def IsAlgebraicDetIdentityCondition {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (detIdentity_2 K x) (y c / y c₀)
def finrankLeMinpoly {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def subalgebraMvPolynomial {M : ℕ} (𝒯 : Finset (Finset (toLexInProof g M))) (x : elimAddCases g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def ExpValuationConditionCondition (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ → ∀ y,
  Real.exp (-(C * (1 + relBoundArithmeticAction τ))) ≤ ‖ringHomBound M τ y‖ ∧ ‖ringHomBound M τ y‖ ≤ C
structure ValuationCondition (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (toLexInProof g M))) : Prop where
  maxIdentity : MatrixZModCondition g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)
  base : Base g M c 𝒯
  low : ExpValuationConditionCondition g M c
  overSpec : FromBlocksMetricCondition g M
structure OffMonoBaseVarTData (g r M : ℕ) (𝒯 : Finset (Finset (toLexInProof g M))) : Prop where
  off : ∀ T ∈ detEqUniv g r, subalgebraMvPolynomial 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∃ (π : Ox r → toLexInProof g M ≃ toLexInProof g M) (ζ : elimAddCases g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ detEqUniv g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (arithmeticActionImpl γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ subgroupInProof_5 g r M ↔ baseVarInProof γ ∧ ∀ T ∈ detEqUniv g r, IdealIndRenameBindData (co M T) (co M (arithmeticActionImpl γ.1 T))
  fin : ∃ G : Finset (submoduleAddSubmonoid (g + r)), ∀ γ, baseVarInProof γ → (∀ δ ∈ subgroupInProof_5 g r M, γ * δ * γ⁻¹ ∈ subgroupInProof_5 g r M) ∧
    ∃ γ' ∈ G, baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ subgroupInProof_5 g r M
  idealIdentity_2 : ∀ γ ∈ subgroupInProof_5 g r M, (CoreCondition (2 * M) (coeffMembership γ.1) 1 ∨ r = 0 ∧ CoreCondition (2 * M) (coeffMembership γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r, IdealIndRenameBindData (co M T) (co M T') → ∃ γ ∈ subgroupInProof_5 g r M, T' = arithmeticActionImpl γ.1 T
  imm : ∀ T ∈ detEqUniv g r, ∀ (Δ : Pt (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  matrixEqFinitePlace : ∃ C : ℝ, ∀ T ∈ detEqUniv g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(ssImpl T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (elimAddCases g r M → ℂ), IsCompact K → (∀ x ∈ K, subalgebraMvPolynomial 𝒯 x) → ∃ K' ⊆ detEqUniv g r, IsCompact K' ∧
    ∀ T ∈ detEqUniv g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) K'
structure mvPowerSeries_2 (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → elimAddCases g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → elimAddCases g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, DegreeSumCondition (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def mvPowerSeries_2.idealMvPowerSeries {M : ℕ} {𝔲 : Sub r} (Z : mvPowerSeries_2 g r M 𝔲) : Set (Pt (g + r)) :=
  {T ∈ detEqUniv g r | ∀ i, optionEquivLeftEqZero Z.β (co M T) i ≠ 0 ∧ optionEquivLeftEqZero Z.β' (co M T) i ≠ 0}
def mvPowerSeries_2.Z {M : ℕ} {𝔲 : Sub r} (Z : mvPowerSeries_2 g r M 𝔲) : Set (Pt (g + r)) :=
  {T ∈ detEqUniv g r | optionEquivLeftEqZero Z.β (co M T) = optionEquivLeftEqZero Z.β' (co M T)}

def IdealMvPolynomialCondition_3 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ pNeEval g, (∀ y, ringHomBound M τ y ≠ 0) ∧
  (∀ y y', IdealIndRenameBindData (ringHomBound M τ y) (ringHomBound M τ y') → ∃ l : idealMvPowerSeries_2 g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : idealMvPowerSeries_2 g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => ringHomBound M τ (y + t • η) c) (s * ringHomBound M τ y c) 0) → η = 0) ∧
  ∀ x : toLexInProof g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (toLexInProof g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (ringHomBound M τ y) P = 0) → eval x P = 0) → ∃ y, IdealIndRenameBindData (ringHomBound M τ y) x
def B1Impl : Prop := ∀ g r, (∀ T ∈ detEqUniv g r, (∀ (x : idealMvPowerSeries_2 g → ℚ) (b m : Fin r → ℚ),
    linearIndependentEqInl T (Sum.elim x (Sum.elim b (-m)) ∘ (e3Impl g r).symm) = valuationStrictBound_2 (rankLeMinpoly T) (fun i => x i) (morGt T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (ssImpl T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → linearIndependentEqInl (castToBlocks (mulMembership 1 b c) T) (mulMembership 1 b c *ᵥ y) = linearIndependentEqInl T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => linearIndependentEqInl (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ fun j => inlIdentity k.1 j) k.2 *
      ex ((fun j => (inlIdentity k.1 j : ℂ)) ⬝ᵥ ssImpl T *ᵥ (fun j => (inlIdentity k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = spanBound M (rankLeMinpoly T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : elimAddCases (g₁ + g) (r₁ + r) M → elimAddCases g₁ r₁ M) (π₂ : elimAddCases (g₁ + g) (r₁ + r) M → elimAddCases g r M),
    (∀ s ∈ detEqUniv g₁ r₁, ∀ T ∈ detEqUniv g r, ∀ k, co M (boundedDegreeMembership s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def SubringSubCondition_3 : Prop := ∀ g (c : ℝ), 0 < c → PrimesPminLogPminData fun M => ExpValuationConditionCondition g M c
def SubMembershipValuationCondition : Prop := ∀ g, PrimesPminLogPminData fun M => ∃ c 𝒯, ValuationCondition g M c 𝒯
def ProbabilityMeasureMeasureCondition : Prop := ∀ g (γ : submoduleAddSubmonoid g), ∃ e : idealMvPowerSeries_2 g → ℤ, (CoreCondition 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, intermediateFieldInProof_9 (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ y) = s * valuationStrictBound_2 τ (fun i => (e i : ℝ) / 2) y
def MBImpl : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → OffMonoBaseVarTData g r M 𝒯

def TUCondition : Prop := ∀ g r σ (T T' T'' : Pt (g + r)) u u'' α, mapMatrixIdentity_2 α → SrcTgtPureClsData σ T T' u → SrcTgtPureClsData σ (castToBlocks α T) T'' u'' →
  ∃ β, mapMatrixIdentity_2 β ∧ SrcSubMembershipConstSrcData u u'' α β ∧ T'' = castToBlocks β T'
def CoreConditionTCondition : Prop := ∀ g r, (∀ σ (T T' : Pt (g + r)) u, SrcTgtPureClsData σ T T' u →
    (∃ u', SrcTgtPureClsData σ.symm T' T u' ∧ ∀ N, 0 < N → CoreCondition N (u' N * u N) 1) ∧
    (∀ σ' T'' u', SrcTgtPureClsData σ' T' T'' u' → SrcTgtPureClsData (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : Pt (g₁ + r₁)) u₁, SrcTgtPureClsData σ s s' u₁ → SrcTgtPureClsData σ (boundedDegreeMembership s T) (boundedDegreeMembership s' T') fun N => rootMultiplicityEqD (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', SrcTgtPureClsData σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, coeffMembership (u' N) = coeffMembership (u N) ∧ (u' N).submatrix (e3Impl g r' ∘ .inl) (e3Impl g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (e3Impl g r ∘ .inl) (e3Impl g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → CoreCondition 4 (coeffMembership γ.1) 1 → ∀ T ∈ detEqUniv g r, SrcTgtPureClsData (RingEquiv.refl ℂ) T (arithmeticActionImpl γ.1 T) fun _ => γ.1
def MvPolynomialCondition : Prop := ∀ g r M, 0 < M → FromBlocksMetricCondition g M → ∀ σ : ℂ ≃+* ℂ, σ (mvPolynomialInProof_7 M) = mvPolynomialInProof_7 M → ∀ T ∈ detEqUniv g r,
  ∃ T' u, SrcTgtPureClsData σ T T' u ∧ F.ClosedConditionDimCondition_2 (detEqUniv g r) (co M) σ T T'

def ElimPushCondition : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def SubfieldCountableCondition_5 : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def ratFuncAlgebraicClosure : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ finrankLeMinpoly K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  finrankLeMinpoly K x + finrankLeMinpoly (detIdentity_2 K x) y = finrankLeMinpoly K y + finrankLeMinpoly (detIdentity_2 K y) x ∧ (IsAlgebraicDetIdentityCondition K x y ↔ finrankLeMinpoly (detIdentity_2 K x) y = 0) ∧
  ∀ K', K ≤ K' → finrankLeMinpoly K' x ≤ finrankLeMinpoly K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → finrankLeMinpoly K' x = finrankLeMinpoly K x)
def DifferentiableOnBallCondition_3 : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ T ∈ detEqUniv g r,
  finrankLeMinpoly (detIdentity_2 F.AlgebraicNumbersImpl (spanBound M (rankLeMinpoly T))) (co M T) + sd (rankLeMinpoly T) ≤ minpolyIdentity (subDep T) T
def ValuationConditionLieCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, IntegralIdentityLogCondition 𝔥 T →
  T ∈ closure {T' ∈ submoduleSubmodule 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.AlgebraicNumbersImpl}
def IsDomainHenselianLocalRingCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, IntegralIdentityLogCondition 𝔥 T →
  (∀ T' ∈ submoduleSubmodule 𝔥 T, finrankLeMinpoly F.AlgebraicNumbersImpl (co M T') ≤ minpolyIdentity 𝔥 T) ∧ (∃ T' ∈ submoduleSubmodule 𝔥 T, finrankLeMinpoly F.AlgebraicNumbersImpl (co M T') = minpolyIdentity 𝔥 T ∧
    submoduleSubmodule 𝔥 T ⊆ F.detLog (detEqUniv g r) (co M) F.AlgebraicNumbersImpl T') ∧ F.MvPolynomialIsHomogeneousCondition_9 (co M) F.AlgebraicNumbersImpl (submoduleSubmodule 𝔥 T) ∧
  ∀ x, subalgebraMvPolynomial 𝒯 x → (∀ k (P : MvPolynomial (elimAddCases g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ submoduleSubmodule 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ submoduleSubmodule 𝔥 T, IdealIndRenameBindData (co M T') x
def CharZeroCardCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → (∃ finiteSet, F.ModelInProof (detEqUniv g r) (co M) finiteSet) ∧ F.MvPolynomialIsHomogeneousCondition_9 (co M) F.AlgebraicNumbersImpl (detEqUniv g r)
def ValuationConditionSubCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (𝔲 : Sub r) (D : distLeAdd g r M 𝔲),
  (∃ 𝒮 : Set (mvPowerSeries_2 g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ detEqUniv g r, ∃ Z ∈ 𝒮, T ∈ Z.idealMvPowerSeries) ∧ ∀ Z : mvPowerSeries_2 g r M 𝔲, ∀ T ∈ Z.idealMvPowerSeries,
    submoduleSubmodule (detNeAlgebraMap g 𝔲) T ⊆ Z.idealMvPowerSeries ∧ (submoduleSubmodule (detNeAlgebraMap g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → IsAlgebraicDetIdentityCondition ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : Pt (g + r) in 𝓝[detEqUniv g r] T, Matrix.of (S T') ∈ submoduleMatrix_6 ℂ 𝔲 ∧ T' + distBound_6 g (Matrix.of (S T')) ∈ Z.Z
def SubringMonomialIsOfFinAdCondition : Prop := ∀ g r M c 𝒯, ValuationCondition g M c 𝒯 → ∀ (𝔲 : Sub r) (D : distLeAdd g r M 𝔲), F.MvPolynomialIsHomogeneousCondition_9 D.θ F.AlgebraicNumbersImpl (detEqUniv g r) ∧
  (∀ (K : Subfield ℂ), F.mvPolynomialIsHomogeneous_3 D.θ K ⊆ F.mvPolynomialIsHomogeneous_3 (co M) K ∧ (∀ W, F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ K) W ↔
    F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 (co M) K) W ∧ ∀ T ∈ W, submoduleSubmodule (detNeAlgebraMap g 𝔲) T ⊆ W) ∧
    ∀ T ∈ detEqUniv g r, finrankLeMinpoly K (D.θ T) ≤ finrankLeMinpoly K (co M T) ∧ finrankLeMinpoly K (co M T) ≤ finrankLeMinpoly K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (detEqUniv g r) D.isHomogeneousIdentity (D.detLog K T) = finrankLeMinpoly K (D.θ T)) ∧
      (submoduleSubmodule (detNeAlgebraMap g 𝔲) T ⊆ F.detLog (detEqUniv g r) (co M) K T → finrankLeMinpoly K (co M T) = finrankLeMinpoly K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, baseVarInProof γ → F.SubInfinitePlaceBasicTagCases (detEqUniv g r) D.isHomogeneousIdentity fun T T' => T ∈ detEqUniv g r ∧ T' = arithmeticActionImpl γ.1 T
def MvPolynomialSubgroupCondition_8 : Prop := ∀ g, PrimesPminLogPminData fun M => ∀ r (𝔮 𝔟 lieInProof_139 : Lie (g + r)) subInProof_23 (a a' : Pt (g + r)), LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 → IntegralIdentityLogCondition 𝔮 a →
  a' ∈ submoduleSubmodule 𝔟 a → IntegralIdentityLogCondition lieInProof_139 a' →
    (∀ 𝔲 (D : distLeAdd g r M 𝔲) (D₁ : distLeAdd g r M subInProof_23), detNeAlgebraMap g 𝔲 ≤ 𝔟 → IsAlgebraicDetIdentityCondition F.AlgebraicNumbersImpl (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (elimAddCases g r M × elimAddCases g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgebraicNumbersImpl) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ detEqUniv g r, ∀ p' ∈ detEqUniv g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ subgroupInProof_5 g r M, ∃ γ' ∈ subgroupInProof_5 g r M, IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 p) ∧ IntegralIdentityLogCondition lieInProof_139 (arithmeticActionImpl γ'.1 p') ∧ arithmeticActionImpl γ'.1 p' ∈ submoduleSubmodule 𝔟 (arithmeticActionImpl γ.1 p)
end OptimalSubvarieties
