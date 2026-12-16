import P.PureShimuraVarieties.AdicGaloisImages.YExt
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
open Dt

namespace Dt
variable (D : Dt)
def KillingFormToSubmoduleCondition (P : memPts D.n) (c : ℝ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, SiegelModularVarieties.submoduleInProof_3 c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.summableGtExp y * P.1.map (Int.cast : ℤ → ℝ)) χ
def lieMvPolynomial (y : MatrixMvPolynomialCondition D.n ℝ) : Set (MatrixMvPolynomialCondition D.n ℝ) := fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule (D.subDep y) y)
def LieMvPolynomialCondition (S : Set (MatrixMvPolynomialCondition D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.IntegralIdentityLogCondition U y ∧ D.MatrixSubmoduleCondition U N ∧ S = fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)
def EncArrTopEncData (y : MatrixMvPolynomialCondition D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.IntegralIdentityLogCondition U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.subDep y) ∧ D.MatrixSubmoduleCondition U N
abbrev subMembershipSubalgebra := Special D.L D.y₀ (D.subMembership 3)
variable {D} (C : D.BaseBaseIsAlgebraicYData)
def BaseBaseIsAlgebraicYData.subalgebraInProof (k : IntermediateField ℚ ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def BaseBaseIsAlgebraicYData.DerivationMvPolynomialCondition (k : IntermediateField ℚ ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end Dt
def BaseCondition (P : ∀ (D : Dt) (_ : ℕ) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : Dt) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def SubmoduleIsHomogeneousCondition : Prop := ∀ D : Dt, ∃ (c : ℝ) (PP : Finset (memPts D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c (arithmeticAction γ y)
def AnalyticAtFderivCondition : Prop := ∀ (D : Dt) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧ ∀ y, D.KillingFormToSubmoduleCondition P c y → ∃ a ∈ 𝒞, y ∈ a.set
def LieDerivationCondition : Prop := ∀ (D : Dt) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.KillingFormToSubmoduleCondition P c y → D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U N →
  ∃ v : FlipCondition D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, zeroLocusGt (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • zeroLocusGt a - zeroLocusGt (v *ᵥ a)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0
def SubringBaseCondition : Prop := ∀ (D : Dt) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def CharZeroFamCondition_2 : Prop := BaseCondition fun D M _ _ θ => ∀ W, SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W ↔
  SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc (D.subMembership M) W = W
def SequenceOfBlowupsCondition : Prop := BaseCondition fun D _ _ _ θ => ∀ y c₀, D.MetricBallCondition y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.SubSubmoduleCondition U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.submoduleSubmodule U (y 0)) ∧ ∀ a b,
    MvPolynomialMetricCondition a (fun t => D.co D.y₀ (y t)) → MvPolynomialMetricCondition b (fun t => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (y t)) → D.minpolyIdentity U (y 0) + 1 ≤ a + b
def TorCondition : Prop := BaseCondition fun D M _ _ θ => ∀ W, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W →
  ∃ (B : Set (MatrixMvPolynomialCondition D.n ℝ)) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (U : CoeffConstantZeroCondition D.n), B ⊆ W ∧ h ∈ SiegelModularVarieties.F.isHomogeneousIdentity θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ fixedFieldMemIcc (D.subMembership M) B) ∧
    (∀ f f', D.OpensDifferentiableAtToMulData f → D.OpensDifferentiableAtToMulData f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.valuationPrimes U y ∧ B ⊆ D.submoduleSubmodule U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → memPts D.n),
      (∀ i, γ i ∈ D.subMembership M ∧ ∀ y ∈ B, arithmeticAction (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def IsAlgClosedIdealCondition : Prop := BaseCondition fun D _ _ _ θ => ∀ (a : D.IsCompactIndLinearIndependentYData) V (ε : ℝ), SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (MatrixMvPolynomialCondition D.n ℝ)) (v : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ),
      D.MetricBallCondition y ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.DifferentiableOnIccCondition (w t) (y t)
def CharZeroFamCondition : Prop := BaseCondition fun D M _ _ θ => ∀ U y, D.SubSubmoduleCondition U y →
  SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) ∧
    SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) = D.minpolyIdentity U y
def LieValuationPrimesCondition_2 : Prop := ∀ (S : EvenAevalIdentityValuationData) (D : Dt) σ y y' u, (S.C D).SrcTgtCoreConditionToRData σ y y' u → D.sd y' = D.sd y ∧
  SupportMonomialCondition u (D.subDep y) (D.subDep y') ∧ ∀ U, D.valuationPrimes U y → ∃ U', D.valuationPrimes U' y' ∧ SupportMonomialCondition u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.minpolyIdentity U' y' = D.minpolyIdentity U y ∧
    ∀ x ∈ D.submoduleSubmodule U y, ∃ x' ∈ D.submoduleSubmodule U' y', ∃ v, (S.C D).SrcTgtCoreConditionToRData σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.subMembership 3,
      arithmeticAction γ '' D.submoduleSubmodule U' y' = D.submoduleSubmodule U' y' ∧ expSym N (v N) (γ.1 * u N)
def YUCondition : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) σ α y y' y'' u u'', D.Hom D' α → C.SrcTgtCoreConditionToRData σ y y' u →
  C'.SrcTgtCoreConditionToRData σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ SrcSubMembershipConstSrcData u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : Dt) {g : ℕ} (U : CoeffConstantZeroCondition D.n) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) (τ : SiegelModularVarieties.Pt g) : Prop :=
  D.valuationPrimes U y ∧ τ ∈ SiegelModularVarieties.pNeEval g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, SiegelModularVarieties.SubringIsHomogeneousOneData (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] SiegelModularVarieties.matrixSymplecticGroup g ℝ, (∀ x, r (isAdicCompleteIdeal x) = SiegelModularVarieties.toR (ρ x)) ∧
      ∀ x ∈ submoduleInProof_2 U, SiegelModularVarieties.ofRealIdentity τ * r x - r x * SiegelModularVarieties.ofRealIdentity τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def CoreConditionCondition : Prop := ∀ (S : EvenAevalIdentityValuationData) (D : Dt) (g : ℕ) U ρ σ y y' u (τ τ' : SiegelModularVarieties.Pt g) v, Real D U ρ y τ →
  (S.C D).SrcTgtCoreConditionToRData σ y y' u → SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' v → SiegelModularVarieties.CoreCondition 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ SupportMonomialCondition u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : SiegelModularVarieties.matrixSymplecticGroup g ℤ), zeroLocusGt a ∈ U → zeroLocusGt b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → SiegelModularVarieties.derivationInProof A = (d : ℚ) • ρ (zeroLocusGt a) → SiegelModularVarieties.derivationInProof B = (d : ℚ) • ρ' (zeroLocusGt b) →
        SiegelModularVarieties.CoreCondition N (v N * A) (B * v N)
def CoreConditionSpanInsertCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y u, C.SrcTgtCoreConditionToRData σ y y u → ∀ a, ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def IsDomainFiniteTypeCondition : Prop := ∀ (S : EvenAevalIdentityValuationData) (D : Dt), SiegelModularVarieties.F.Spec D.X ((S.C D).θ 3) D.subMembershipSubalgebra D.lieMvPolynomial D.LieMvPolynomialCondition ((S.C D).ζ 3)
def NumberFieldSubmoduleCondition : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  SiegelModularVarieties.F.ClosedDimCondition D.X θ D.lieMvPolynomial D.LieMvPolynomialCondition
def BaseSubalgebraCondition : Prop := (∀ D : Dt, ∃ (r : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  SiegelModularVarieties.F.ClosedConditionCondition_2 D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) D.subMembershipSubalgebra) → ZilberPink
def ContainsSpecialLinearCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  ∃ N, D.EncArrTopEncData y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def AffineHeightInlIdentityCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k N, (S.C D).subalgebraInProof k y → D.EncArrTopEncData y N →
  (S.C D).DerivationMvPolynomialCondition k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : CoeffConstantZeroCondition D.n) (X : ℕ), U ≠ ⊥ ∧
    D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ D.MatrixSubmoduleCondition U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def ContainsSpecialLinearPderivCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y k U X, (S.C D).subalgebraInProof k y → D.valuationPrimes U y → U ≤ D.subDep y → U ≠ ⊥ →
  D.MatrixSubmoduleCondition U X → ∃ y₁ k₁, (S.C D).subalgebraInProof k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.subDep y₁) < Module.finrank ℚ (D.subDep y) ∧ ∀ N₁, D.EncArrTopEncData y₁ N₁ → ∃ N, D.EncArrTopEncData y N ∧ N ≤ (X + N₁ + 2) ^ c
def ToRCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, SiegelModularVarieties.F.ClosedDimCondition_3 D.X ((S.C D).θ 3) D.lieMvPolynomial D.LieMvPolynomialCondition ⊥
def NumberFieldDifferentiableOnCondition_2 : Prop := ∀ S, ContainsSpecialLinearCondition S → AffineHeightInlIdentityCondition S → ContainsSpecialLinearPderivCondition S → ToRCondition S
def NumberFieldDifferentiableOnCondition : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : EvenAevalIdentityValuationData → Prop) (t : SiegelModularVarieties.F.ModelSpecCondition_4) (sys : ∃ S, W S) (spec : IsDomainFiniteTypeCondition) (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (st : BaseSubalgebraCondition)
    (evalMemMul : ∀ S, W S → ContainsSpecialLinearCondition S) (ht : ∀ S, W S → ContainsSpecialLinearCondition S → AffineHeightInlIdentityCondition S) (lt : ∀ S, ContainsSpecialLinearPderivCondition S) (ofRealIdentity : NumberFieldDifferentiableOnCondition_2) : ZilberPink := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (ofRealIdentity S (evalMemMul S w) (ht S w (evalMemMul S w)) (lt S) D) (fixedFieldMemIcc D _ _ _ b)⟩

end PureShimura
