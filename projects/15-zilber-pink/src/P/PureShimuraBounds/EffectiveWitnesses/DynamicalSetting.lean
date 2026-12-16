import P.IntegralShimuraModels.AutomorphicGradedModel.SubringSubCondition
import P.IntegralShimuraModels.IntegralExpansions.UniformBounds
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleConditionCondition
import P.PureShimuraVarieties.AdelicGaloisAction.GeneralPosition
import P.IntegralShimuraModels.IntegralAffineCharts.PadicAlgClCompletion
import P.IntegralShimuraModels.IntegralAffineCharts.MatrixSubmoduleMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius Matrix MvPowerSeries
open matrixInProof_3 (valuationSubringInProof DenEqvCondition subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition isAlgebraicIff idealEqFinrank algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition Bd subfieldInProof_2 ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic OverValuationCondition_2 SubmoduleSubmoduleValuationCondition SubMembershipCoprimeRedUData DepTauCardDepData DomIsDomainIsUnitSubringData placeMax Frame)
open LieSubmoduleSubmoduleCondition_2 (submoduleInProof_44 valuationSubringTotalDegree modularFormInProof)
open MulSemiringActionCarrier (ProjectiveVarietiesCondition_3 SubalgebraStdCondition_2 SubgroupValuationSubringCoprimePhi SubalgebraCarrier)
section
variable (b b' : ℕ) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate)
def UnpairPairCoprimeCondition : Prop := (Bp b fun p v => ∀ M ∈ ActValidCondition D.n p, unpairPair v C c 1 1 M 0) ∧
  BsImpl b fun p v => ∀ M j : ℕ, M.Coprime p → unpairPair v C c 1 1 M j ∧ ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ → unpairPair v C c p δ M j
def valuationSubringInProof_8 : Prop := UnpairPairCoprimeCondition b C c 𝔱 ∧ BsImpl b fun _ v => subringInProof_17 v C c
def MatrixSubmoduleCondition (M r : ℕ) : Prop := BsImpl b fun _ v => ∀ Δ x, HeckeFrobenius.submoduleCompletion o (EqvCenCondition D r M) Δ → o.pr x = c → m.Pt v.V x → MvPolynomialIsHomogeneousCondition_2 m v.V Δ x
def MatRationalPointCondition : Prop := BsImpl b fun p v => ∀ δ x I τ, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → o.pr x = c → m.RationalPointInProof AlgebraicNumbersImpl x → OverValuationCondition m v.V x I τ → ∃ s Φ,
  endInProof m v.V p s δ Φ x I τ ∧ ∀ w, submoduleInProof_3 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.matrixInProof_16 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → subringInProof_3 m v.V w (m.Γ ⊓ cjImpl δ m.Γ) y → m.Pt v.V (s • δ • y) ∧ subringPadicAlgCl m v.V Φ (m.Γ ⊓ cjImpl δ m.Γ) y
def ElimSubmoduleCondition (M r : ℕ) (U : CoeffConstantZeroCondition D.n) : Prop := ∀ x, o.pr x = c → elimInProof_4 m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, IsAlgebraicSubringCondition b' (ξ i)) ∧ submoduleInProof_6 c o m I U ⊆ Submodule.span ℂ W ∧ BsImpl b' fun _ v => (∀ y ∈ D.submoduleSubmodule U c, MvPolynomialIsHomogeneousCondition_4 v C y) ∧
    ∀ Δ j j', HeckeFrobenius.submoduleCompletion o (CenMatrixCondition r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.matrixInProof_16 j f → T.matrixInProof_16 j' f' →
      (∀ y I τ, OverValuationCondition m v.V y I τ → subringInProof_21 v.V (τ f) ∧ subringInProof_21 v.V (τ f')) → AevalNormCondition v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.Pt v.V y → o.pr y ∈ D.submoduleSubmodule U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, OverValuationCondition m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
structure Z (R : ℕ) {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (C : D.BaseBaseIsAlgebraicYData) (M : ℕ) (m : T.AlgebraicNumbersMatrixIntermediate) : Prop extends subalgebraInProof R o 1 C M m where
  eq : C = S.C D
def SubgroupConditionCondition (P : ∀ D : Dt, D.BaseBaseIsAlgebraicYData → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → mvPowerSeries_3 D R → P D C R
def subringMvPowerSeries_9 (P : ∀ D : Dt, MatrixMvPolynomialCondition D.n ℝ → CoeffConstantZeroCondition D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → P D c 𝔱 R
def SubgroupCondition_10 (P : ∀ D : Dt, D.BaseBaseIsAlgebraicYData → MatrixMvPolynomialCondition D.n ℝ → CoeffConstantZeroCondition D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → KerIsOfFinAddOrderRangeKerData D c 𝔱 R → P D C c 𝔱 R
def EvalElimCondition_2 (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def SubgroupSubmoduleDepCondition (P : ∀ (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (_ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, ValuationSubringOverCondition ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def subringMvPowerSeries_6 (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData) (_ : MatrixMvPolynomialCondition D.n ℝ) (_ : CoeffConstantZeroCondition D.n) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def submoduleDep_5 (P : ∀ (D : Dt) (_ : CoeffConstantZeroCondition D.n) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, KerIsOfFinAddOrderRangeKerData D (SubgroupMatRangeMatData.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → elimInProof_4 m R x → P D 𝔱 T o m x R

def SubgroupMvPolynomialCondition : Prop := ∀ (D : Dt) M R, mvPowerSeries_3 D R → subringInProof M R → ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Z S (F R) o (S.C D) M m ∧
  mvPolynomialInProof_2.submoduleInProof_3 D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def SubalgebraTopCondition_2 : Prop := EvalElimCondition_2 S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : SubgroupMatRangeMatData T₁ D₁) m₁ α (z : MatrixMvPolynomialCondition D.n ℝ), Z S R o₁ C₁ M₁ m₁ → subalgebraInProof_3 R α → MvPolynomialMatrixCondition ℝ R z →
  Top.KInProof D₁ D α z → ∃ (T' : subgroupInProof) (m' : T'.AlgebraicNumbersMatrixIntermediate) (e : Ext m₁ m') (L : matrixInProof_25 T T'), T'.EvalIsCompactCondition ∧ ModelElimCondition m' R ∧ Ls m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = matrixInProof_4 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.matrixInProof_16 j f → D₁.OpensDifferentiableAtToMulData fun y => T'.ev (e.x.symm (o₁.sec y)) f
def matrixInProof_72 : Prop := subringMvPowerSeries_9 fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (MatrixMvPolynomialCondition D.n ℂ), (∀ i j, IsAlgebraicSubringCondition (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ integralBound 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : FlipCondition D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ integralBound 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def PolynomialSubringCondition : Prop := ∀ D 𝔱 R, One D 𝔱 → KerIsOfFinAddOrderRangeKerData D D.y₀ 𝔱 R → ∃ ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱, ValuationSubringOverCondition ρ (F R)
def SubalgebraCastCondition : Prop := subringMvPowerSeries_9 fun _ c 𝔱 R => ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → ∃ D₁ differentiableAtInProof_34 φ z, IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z ∧ KerIsOfFinAddOrderRangeKerData D₁ D₁.y₀ differentiableAtInProof_34 (F R) ∧
  subalgebraInProof_3 (F R) (φ.map Int.cast) ∧ MvPolynomialMatrixCondition ℝ (F R) z
def ValuationSubringTranscendental : Prop := ∀ D R, mvPowerSeries_3 D R → (∃ c, D.FiniteDimensionalStarCondition c ∧ MvPolynomialMatrixCondition ℝ (F R) c) ∧ (Top.CastAddCondition D → ∃ 𝔱, KerIsOfFinAddOrderRangeKerData D D.y₀ 𝔱 (F R))
def IsAlgebraicSubringCondition_2 : Prop := ∀ D R e, mvPowerSeries_3 D R → GaloisActionOnPoints.SubmoduleSpanCondition_4 D e → (∀ i j, IsAlgebraicSubringCondition (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → FlipCondition D.n ℤ),
  (∀ i, IsAlgebraicSubringCondition (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • idealEqFinrank (isAlgebraicIff (Y i))
def SubfieldSubringCondition : Prop := subringMvPowerSeries_9 fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ hRBoundIdentity.GeneralPositionImpl c 𝔱 d
def LieMvPolynomialCondition_4 : Prop := CharZeroCondition_7 fun _ m R => Ab (F R) fun _ V => IntegralAffineCharts.aLeCard.mvPolynomialInProof_6 m V
def PtsTailGtCondition : Prop := SubgroupConditionCondition S fun D C R => ∀ k : ℕ, (∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ existsSingle_2 (F R), σ a = a) →
  D.subsemiringDep D α → D.subsemiringDep D β → C.SrcTgtCoreConditionToRData σ x x' u → C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α x) x'' u'' → SrcSubMembershipConstSrcData u u'' α β → ∀ i j,
    σ (C.θ 3 (algebraicIndependentEqZero α x) i / (D.castGt (idealEqFinrank α) x ^ k * C.θ 3 x j)) = C.θ 3 (algebraicIndependentEqZero β x') i / (D.castGt (idealEqFinrank β) x' ^ k * C.θ 3 x' j)
def isLeftIsRight : Prop := SubgroupConditionCondition S fun _ C R => ∀ M, subringInProof M R → matrixInProof_2 C M (F R)

def AlgSubfieldCondition : Prop := SubalgebraEndCondition_5 fun _ m R => Ab (F R) fun p V => TwoFamGenSymData m V p
def AlgSubfieldCondition_2 : Prop := SubgroupConditionCondition S fun D C R => Ab (F R) fun p V => ∀ h y, MBImpl.AlgImpl C y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ ActValidCondition D.n p, MBImpl.subfieldInProof_2 V C Q s y
def PolynomialValuationCondition : Prop := SubgroupConditionCondition S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, MBImpl.polynomialInProof_4 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, DenEqvCondition D D q α ∧ MBImpl.polynomialInProof_4 ⟨V, h⟩ C (algebraicIndependentEqZero α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (MvPolynomialIsHomogeneousCondition_4 ⟨V, h⟩ C (algebraicIndependentEqZero α y) → MvPolynomialIsHomogeneousCondition_4 ⟨V, h⟩ C y)
def SubfieldExistsSingleCondition : Prop := SubgroupConditionCondition S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, MBImpl.subfieldInProof_2 V C Q s y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ C y
def ExistsSingleSubringCondition : Prop := EvalElimCondition_2 S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ existsSingle_2 R, σ a = a) → C.SrcTgtCoreConditionToRData σ y y' u → 0 < N →
  MBImpl.MatrixZModCondition (D' := D) o 1 N A → m.subringInProof A → expSym (3 * N) (u (3 * N)) 1 → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.aevalEqU A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.SrcTgtCoreConditionToRData σ (MBImpl.mvPolynomialEqAeval o 1 x) (MBImpl.mvPolynomialEqAeval o 1 x') v → expSym (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SubgroupEquivSubmoduleCondition σ Φ A x x'
def ElimMvPolynomialCondition : Prop := EvalElimCondition_2 S fun D C M T o m R => (∀ y, D.FiniteDimensionalStarCondition y → MvPolynomialMatrixCondition ℝ R y → ∃ x, o.pr x = y ∧ elimInProof_4 m (F R) x) ∧ Bp (F R) fun p v => TwoFamGenSymData m v.V p ∧
  (∀ x, MvPolynomialIsHomogeneousCondition_4 v C (o.pr x) ↔ ∃ t : ℂˣ, m.Pt v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → IndexMatrixCondition_2 v o m m.Γ {y | subfieldInProof_2 v C h y}) ∧
  (M = 3 → (∀ y y', matrixInProof_3.submoduleAddSubmonoid v C 3 0 y y' ↔ ∃ i, HasDerivAtCondition v C i y ∧ HasDerivAtCondition v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.matrixInProof_16 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.Pt v.V x → (subfieldInProof_2 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → m.Et v.V A → lamInProof v C (M * N) j ∧
    (∀ x x', matrixInProof_3.submoduleAddSubmonoid v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.expSym v.V A (t • x) (t' • x')) ∧
    ∀ i f, Bd v C (3 * N) i f → IndexMatrixCondition_2 v o m A {y | HasDerivAtCondition v C i y ∧ v.V.valuation (f y) = 1}

def mulIdentityEqMatrix : Prop := ∀ D 𝔱 (ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱) M R, mvPowerSeries_3 D R → ValuationSubringOverCondition ρ R → subringInProof M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* FlipCondition D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.subMembership M, μ g = isAlgebraicIff γ.1) → (∀ γ ∈ D.subMembership M, isAlgebraicIff γ.1 ∈ Set.range μ) →
      mulIdentity Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → DenEqvCondition D D d η → η * η' = 1 → Commute η (isAlgebraicIff ρ.ω) →
    DimFinrankCondition ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def UltrafilterFilterCondition : Prop := SubgroupSubmoduleDepCondition S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.DifferentiableExpCondition_2 V
def logHeightDistinct : Prop := SubgroupSubmoduleDepCondition S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ elimInProof_4 m (F R) x ∧ Ab (F R) fun p V => TwoFamGenSymData m V p ∧ m.DifferentiableExpCondition_2 V ∧ m.Pt V x ∧ (∀ σ, mulIdentity m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (InjInjectivePadicValNatData (existsSingle_2 (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), IntegralExpansions.mvPowerSeries r →
      (∀ j, DimFinrankCondition ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, IntegralExpansions.FamImpl p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (onePointSubfield m V j) / r (onePointSubfield m V l)) = (r (onePointSubfield m V j) / r (onePointSubfield m V l)) ^ p)
def IsHomogeneousAevalCondition : Prop := SubgroupSubmoduleDepCondition S fun _ 𝔱 ρ M T o m R => BsImpl (F R) fun r _ => Bp (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, HeckeFrobenius.submoduleCompletion o (EqvCenCondition _ r M) Δ →
  (∀ j, DimFinrankCondition v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, NumberFieldValuationCondition_2.subgroupInProof_4 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, HeckeFrobenius.subringInProof m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def DynamicalSettingImpl : Prop := SubgroupSubmoduleDepCondition S fun D _ _ M _ o m R => BsImpl (F R) fun r _ => MatrixSubmoduleCondition (F r) D.y₀ o m M r

def SubmoduleCompletionCoprimeCondition : Prop := EvalElimCondition_2 S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', HeckeFrobenius.submoduleCompletion o (EqvCenCondition D r N) Δ ∧ HeckeFrobenius.submoduleCompletion o (CenMatrixCondition r N U) Δ') ∧ (Bp (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, SubalgebraCondition_5 v o (M * N) j A ∧ HeckeFrobenius.subringInProof m A ∧ (j = 0 → N ∈ ActValidCondition D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → DenEqvCondition D D d (o.mat η) → SubalgebraCondition_5 v o (M * N * d ^ 2) j A' → A' ≤ cjImpl η A) ∧
  ∀ c 𝔱, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → Bp (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.aevalEqU A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def ExpSymCoprimeCondition : Prop := EvalElimCondition_2 S fun _ C M T o m R => Bp (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → ClosedAppSubAppData C o m M σ u Ψ →
  N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → (∀ f, Ψ f ∈ T.aevalEqU A ↔ f ∈ T.aevalEqU A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.aevalEqU A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → ValuationAlgebraMapCondition v N j (isAlgebraicIff (u (N * p ^ j)) * o.mat d) (o.mat d' * isAlgebraicIff (u (N * p ^ j)))
def SubringValuationPrimesCondition : Prop := ∀ (D : Dt) M R, mvPowerSeries_3 D R → subringInProof M R → D.valuationPrimes ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : valuationSubringInProof p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → DenEqvCondition D D (p ^ i) δ → matrixInProof_3.Eqv p 3 δ 1 → p ≠ 3 → AdelicGaloisAction.Wf D u u' → (∀ z : FlipCondition D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → expSym N (u N * z) (z * u N)) → (∀ N, 0 < N → numberFieldHeight v M 1 (N * N₁) 0 δ u → matrixInProof_3.Eqv p N δ (isAlgebraicIff (u N))) ∧
    ((∀ j, numberFieldHeight v M 1 1 j δ u) → ∀ j, subalgebraMvPolynomial v D j δ (isAlgebraicIff (u (p ^ j))))
def OneSubgroupZModCondition : Prop := ∀ D 𝔱 R, One D 𝔱 → KerIsOfFinAddOrderRangeKerData D D.y₀ 𝔱 R → BsImpl (F R) fun p _ => ∀ u u' j, AdelicGaloisAction.Wf D u u' → (∀ a ∈ 𝔱, AdelicGaloisAction.SubmoduleParSubalgebraMatrixBindData u a a) →
  ∃ (d : ℕ) (θ : FlipCondition D.n ℚ) (B : FlipCondition D.n ℤ), d.Coprime p ∧ DenEqvCondition D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - isAlgebraicIff (u (p ^ j))) = (p ^ j : ℚ) • isAlgebraicIff B
def CoprimeSubalgebraConditionCondition_2 : Prop := EvalElimCondition_2 S fun D C M _ o m R => Bp (F R) fun p v => (∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v C y → MvPolynomialIsHomogeneousCondition_4 v C (algebraicIndependentEqZero α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ ActValidCondition D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → SubalgebraCondition_5 v o (M * N) 0 A → m.Et v.V A) → ∀ η, DenEqvCondition D D d (o.mat η) → intermediateFieldAlgebraicClosure m v.V (.zpowers η)
def OneSubringCondition : Prop := ∀ D (C : D.BaseBaseIsAlgebraicYData) 𝔱 R, One D 𝔱 → C = S.C D → KerIsOfFinAddOrderRangeKerData D D.y₀ 𝔱 R → UnpairPairCoprimeCondition (F R) C D.y₀ 𝔱
def OneSubringCondition_2 : Prop := ∀ D (C : D.BaseBaseIsAlgebraicYData) 𝔱 R, One D 𝔱 → C = S.C D → KerIsOfFinAddOrderRangeKerData D D.y₀ 𝔱 R → BsImpl (F R) fun _ v => subringInProof_17 v C D.y₀
def MeasurableSpaceMeasureCondition_2 : Prop := SubgroupCondition_10 S fun _ C c 𝔱 R => valuationSubringInProof_8 (F R) C c 𝔱
def ValuationSubringPrimeCondition : Prop := EvalElimCondition_2 S fun D C M _ o m R => ∀ c 𝔱 r, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → valuationSubringInProof_8 R C c 𝔱 → r.Prime → r ≤ R → MatrixSubmoduleCondition R c o m M r → MatRationalPointCondition (F R) c 𝔱 o m
def CoprimeCondition : Prop := subringMvPowerSeries_6 S fun _ C c 𝔱 M _ o m R => BsImpl (F R) fun r _ => ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → ElimSubmoduleCondition r (F r) C c o m M r U
def CoprimeSubalgebraConditionCondition_3 : Prop := subringMvPowerSeries_6 S fun _ _ c _ M _ o m R => BsImpl (F R) fun r _ => MatrixSubmoduleCondition (F r) c o m M r
def CoprimeSubalgebraConditionCondition : Prop := subringMvPowerSeries_6 S fun _ _ _ _ M _ o m R => BsImpl (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → m.Et v.V A
def SubmoduleMeasureCondition : Prop := subringMvPowerSeries_9 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → BsImpl (F R) fun r _ => BsImpl (F r) fun p v => (OverValuationCondition_2 v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → OverValuationCondition_2 v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.submoduleSubmodule U c, MvPolynomialIsHomogeneousCondition_4 v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ ValuationPrimesFinrankCondition c 𝔱 U → SubmoduleSubmoduleValuationCondition v (S.C D) r (3 * m) (3 * M) c U
def CoprimeLamCondition : Prop := subringMvPowerSeries_9 fun D _ _ R => (Bp (F R) fun p v => ∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧ BsImpl (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → lamInProof v (S.C D) (3 * M) j ∧ ValuationSubringIdealCondition v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → IntermediateFieldIsAlgebraic v (S.C D) (S.C D) (3 * M) j d
def MatSubmoduleCondition_2 : Prop := subringMvPowerSeries_6 S fun _ C c 𝔱 M T o m R => M = 3 → BsImpl (F R) fun p v => ∀ s δ Φ x I τ w y, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → endInProof m v.V p s δ Φ x I τ → submoduleInProof_3 m v.V τ w → m.Pt v.V y → (∀ γ ∈ m.Γ, subringInProof_3 m v.V w (m.Γ ⊓ cjImpl δ m.Γ) (γ • y) →
    m.Pt v.V (s • δ • γ • y) ∧ subringPadicAlgCl m v.V Φ (m.Γ ⊓ cjImpl δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, subringInProof_3 m v.V w (m.Γ ⊓ cjImpl δ m.Γ) (γ • y) ∧
      matrixInProof_3.frameInProof v C (o.mat (δ * γ)) (o.pr y)
def MatCondition_3 : Prop := subringMvPowerSeries_9 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (Bp (F R) fun p v => ∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
  BsImpl (F R) fun r _ => BsImpl (F r) fun _ v => ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ

def SubringSubmoduleCondition_3 : Prop := ∀ D c 𝔱 M R, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → subringInProof M R → BsImpl (F R) fun p v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ → δ ∈ submoduleInProof_44 D p M δ ∧
  ∃ S : Finset (FlipCondition D.n ℚ), S.card < 2 * p ^ complexDimension D.L D.y₀ ∧ ∀ β ∈ submoduleInProof_44 D p M δ, ∃ t ∈ S, t ∈ submoduleInProof_44 D p M δ ∧ ∃ γ ∈ D.subMembership M, β = t * isAlgebraicIff γ.1
def MatSubmoduleCondition : Prop := EvalElimCondition_2 S fun D _ M T o m R => ∀ c 𝔱, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → BsImpl (F R) fun p v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) →
  o.mat δ ∈ submoduleInProof_44 D p M (o.mat δ) ∧ valuationSubringTotalDegree m.Γ (o.mat ⁻¹' submoduleInProof_44 D p M (o.mat δ)) (2 * p ^ T.n)
def NumberFieldSubmoduleCondition : Prop := EvalElimCondition_2 S fun D C M _ o m R => ∀ c 𝔱, KerIsOfFinAddOrderRangeKerData D c 𝔱 R → valuationSubringInProof_8 R C c 𝔱 → BsImpl (F R) fun p v => ∀ δ η x (d : ℕ), PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) →
  o.pr x = c → m.RationalPointInProof AlgebraicNumbersImpl x → d.Coprime p → DenEqvCondition D D d (o.mat η) → m.Pt v.V (η • x) → ∃ η', DenEqvCondition D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ submoduleInProof_44 D p M (o.mat δ) ∧ modularFormInProof m v.V p (η • x) (η' • x)
def AddSubgroupRowCondition : Prop := SubgroupCondition_10 S fun D C c 𝔱 R => BsImpl (F R) fun _ v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ →
  matrixInProof_3.Stab v C 1 {β | ∃ γ ∈ D.subMembership 3, ∃ γ' ∈ D.subMembership 3, β = isAlgebraicIff γ'.1 * (δ * isAlgebraicIff γ.1)}
def MatMatrixCondition : Prop := subringMvPowerSeries_6 S fun _ C c 𝔱 M T o m R => M = 3 → BsImpl (F R) fun p v => ∀ δ x y i, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.Pt v.V y → FrobeniusCongruences.SumCardNegCardIicData m v.V p δ x y → matrixInProof_3.frameInProof v C (o.mat δ) (o.pr y)
def QuotientSetoidCarrier : Prop := subringMvPowerSeries_6 S fun _ C c 𝔱 M _ o m R => M = 3 → BsImpl (F R) fun _ v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → LieSubmoduleSubmoduleCondition_2.DenArithmeticActionCondition v C o m δ
def SubmoduleCondition_11 : Prop := subringMvPowerSeries_9 fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : FlipCondition D.n ℚ), d ≤ F R ∧ DenEqvCondition D D d δ₀ ∧ algebraicIndependentEqZero δ₀ c = c ∧ ∀ p (v : valuationSubringInProof p) m δ, p.Prime → ¬ p ∣ d →
  DimFinrankCondition v 𝔱 m (Complex.I • comapIdentity c) δ → algebraicIndependentEqZero δ c = c ∧ ∀ (s : DepTauCardDepData) E (k : FlipCondition s.N v.V), Frame s c E → E * idealEqFinrank δ₀ = k.map (↑) * E →
    ∃ g : FlipCondition s.N v.V, (p : ℂ) • (E * idealEqFinrank δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def MvPolynomialAevalCondition_5 : Prop := submoduleDep_5 S fun D 𝔱 _ o m x R => ∀ ε, ProjectiveVarietiesCondition_3 (S.C D) o m ε → ∀ (s : DepTauCardDepData) l (H : PureShimura.SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) μ N₀ K
  (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), SubalgebraStdCondition_2 s H μ → MatrixDerivationCondition s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : valuationSubringInProof p) r m₀ δ, SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, matrixInProof_3.FamImpl v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, matrixInProof_3.BoundMaxOfFnData v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def MeasurableSpaceMeasureCondition_3 : Prop := submoduleDep_5 S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ Bp (F R) fun p v =>
  (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    (InjInjectivePadicValNatData (existsSingle_2 (F R)) v.V p → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ SubalgebraCarrier o m v.V p δ x)
def submoduleMatrix_4 : Prop := EvalElimCondition_2 S fun D C M _ o m R => M = 3 → ∀ s K ε (W : IntegralAffineCharts.DetIdentityAlgAlgebraicNumbersToData D C s K) ψ l (H : PureShimura.SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) N, IntegralAffineCharts.periodPair_4 o m ε W ψ → existsSingle_2 (F R) ≤ K →
  IntegralAffineCharts.PrimrecPrimrecRelCondition (IntegralAffineCharts.DetIdentityAlgAlgebraicNumbersToData.FinFiniteDimensionalAlgebraicData.act (W := W) (H := H) (N := N)) ∧ IntegralAffineCharts.PrimrecPrimrecRelCondition (IntegralAffineCharts.DetIdentityAlgAlgebraicNumbersToData.FinFiniteDimensionalAlgebraicData.idealMembership_2 (W := W) (H := H) (N := N))
def NumberFieldPrimeCondition : Prop := ∀ D R, mvPowerSeries_3 D R → Top.CastAddCondition D → ∃ c ≤ F R, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u → expSym N (u N) 1

end PureShimuraBounds.M
