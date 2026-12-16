import P.PureShimuraVarieties.LieLattices.UY
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
open Dt

def algebraMapIffMul {n : ℕ} (γ : memPts n) : FlipCondition n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def integralBound {n : ℕ} (U : CoeffConstantZeroCondition n) : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := Submodule.span ℂ ((fun x => comapIdentity (isAdicCompleteIdeal x)) '' (U : Set (MatrixMvPolynomialCondition n ℚ)))
def matrixInProof_4 {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace Dt
variable (D : Dt)
def cenImpl (U : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def aevalEqPolynomial (U : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) := integralBound U ⊓ LinearMap.range (D.pm y).mulVecLin
def AddSubmonoidFormIsHomogeneousData (U : CoeffConstantZeroCondition D.n) (N : ℕ) (v : FlipCondition D.n ℤ) : Prop := 0 < N ∧ ∀ a, zeroLocusGt (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • zeroLocusGt a - zeroLocusGt (v *ᵥ a)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0
def FiniteDimensionalStarCondition (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ D.aevalEqPolynomial (D.subDep y) = ⊥
def relBound_6 (S K : Set (MatrixMvPolynomialCondition D.n ℝ)) : Set (Set (MatrixMvPolynomialCondition D.n ℝ)) :=
  {Y | (∃ γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ Y = arithmeticAction γ '' S) ∧ (Y ∩ K).Nonempty}
def GeneralPositionImpl (S : Set (MatrixMvPolynomialCondition D.n ℝ)) (x : MatrixMvPolynomialCondition D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.subMembership 3, arithmeticAction γ x ∈ S → arithmeticAction γ '' S = S
def MvPolynomialEvalCondition_6 (B : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop :=
  ∀ f f', D.OpensDifferentiableAtToMulData f → D.OpensDifferentiableAtToMulData f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def MonoFamIsClosedIInterData (B : Set (MatrixMvPolynomialCondition D.n ℝ)) (U : CoeffConstantZeroCondition D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → memPts D.n),
  (∀ i, γ i ∈ D.subMembership 3 ∧ ∀ y ∈ B, arithmeticAction (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (algebraMapIffMul (γ i) - 1)
variable {D} (C : D.BaseBaseIsAlgebraicYData)
def BaseBaseIsAlgebraicYData.CoreConditionGeneralPosition (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (N : ℕ) (x x' : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ v, C.SrcTgtCoreConditionToRData σ x x' v ∧ expSym N (v N) (u N)
def BaseBaseIsAlgebraicYData.GeneralPositionArithmeticAction (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (B S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.CoreConditionGeneralPosition σ u N x x'
end Dt
namespace F
def CanonicalHeightsImpl : Prop := ∀ (D : Dt) (M : ℕ), (∀ γ, γ ∈ D.subMembership M ↔ ArithmeticActionCondition_2 D.L D.y₀ γ ∧ expSym M γ.1 1) ∧
  ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → D.subsemiringDep D (algebraMapIffMul γ)
def LieSubmoduleCondition : Prop := ∀ (D : Dt) U y, D.SubSubmoduleCondition U y → (∃ N, D.MatrixSubmoduleCondition U N) ∧ (∀ N, D.MatrixSubmoduleCondition U N ↔ ∃ v, D.AddSubmonoidFormIsHomogeneousData U N v) ∧
  (∃ a ∈ submoduleInProof_2 U, y - a ∈ submoduleInProof_2 (D.cenImpl U)) ∧ D.SubSubmoduleCondition (D.cenImpl U) y ∧ D.IntegralIdentityLogCondition (D.subDep y) y ∧
  (∀ x ∈ D.X, x ∈ D.submoduleSubmodule U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.minpolyIdentity U y ∧ D.MvPolynomialEvalCondition_6 (D.submoduleSubmodule U y) ∧
  ∀ N v, D.AddSubmonoidFormIsHomogeneousData U N v → ∀ x ∈ D.X, D.DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) x ↔ D.SubSubmoduleCondition U x
def LieSubmoduleSubmoduleCondition : Prop := ∀ (D : Dt) U y, D.SubSubmoduleCondition U y → (∀ x ∈ D.submoduleSubmodule U y, D.SubSubmoduleCondition U x ∧ D.minpolyIdentity U x = D.minpolyIdentity U y) ∧
  (∀ U', D.SubSubmoduleCondition U' y → D.submoduleSubmodule U y ⊆ D.submoduleSubmodule U' y → D.minpolyIdentity U y ≤ D.minpolyIdentity U' y ∧ (D.minpolyIdentity U' y ≤ D.minpolyIdentity U y → D.submoduleSubmodule U y = D.submoduleSubmodule U' y)) ∧
  ∀ (O : Set (MatrixMvPolynomialCondition D.n ℝ)) (𝒳 : Set (Set (MatrixMvPolynomialCondition D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.SubSubmoduleCondition U' y' ∧ S = D.submoduleSubmodule U' y') → O ∩ D.submoduleSubmodule U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.submoduleSubmodule U y ⊆ S
def LieValuationPrimesCondition : Prop := ∀ (D : Dt) U y, (D.SubSubmoduleCondition U y → ∃ U₀ ≤ U, D.valuationPrimes U₀ y ∧ D.submoduleSubmodule U₀ y = D.submoduleSubmodule U y) ∧
  (D.valuationPrimes U y → (∀ x ∈ D.submoduleSubmodule U y, D.valuationPrimes U x) ∧ D.aevalEqPolynomial U = U ∧
    ∀ U' y', D.SubSubmoduleCondition U' y' → D.submoduleSubmodule U y ⊆ D.submoduleSubmodule U' y' → U ≤ U')
def LieSubmoduleSubmoduleCondition_3 : Prop := ∀ (D : Dt) U y, (D.IntegralIdentityLogCondition U y → (∀ x, x ∈ D.submoduleSubmodule U y → D.IntegralIdentityLogCondition U x) ∧ D.sd y ≤ D.minpolyIdentity U y ∧
    ∀ x, D.SubSubmoduleCondition U x → D.minpolyIdentity U x = D.minpolyIdentity U y → x ∈ D.submoduleSubmodule U y) ∧
  (D.SubSubmoduleCondition U y → D.IntegralIdentityLogCondition (U ⊔ D.subDep y) y ∧
    D.minpolyIdentity (U ⊔ D.subDep y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.subDep y) y) = D.sd y + D.minpolyIdentity U y)
def SymplecticGroupSubDepCondition : Prop := ∀ (D D' : Dt) α U y, D.subsemiringDep D' α → D.SubSubmoduleCondition U y → D'.SubSubmoduleCondition (U.map α.mulVecLin) (matrixInProof_4 α *ᵥ y) ∧
  (matrixInProof_4 α).mulVec '' D.submoduleSubmodule U y = D'.submoduleSubmodule (U.map α.mulVecLin) (matrixInProof_4 α *ᵥ y) ∧
  D'.minpolyIdentity (U.map α.mulVecLin) (matrixInProof_4 α *ᵥ y) = D.minpolyIdentity U y ∧ D'.subDep (matrixInProof_4 α *ᵥ y) = (D.subDep y).map α.mulVecLin ∧
  (D.valuationPrimes U y → D'.valuationPrimes (U.map α.mulVecLin) (matrixInProof_4 α *ᵥ y))
def LieClosureCondition : Prop := ∀ D : Dt, {y | D.FiniteDimensionalStarCondition y}.Countable ∧ (∀ y ∈ D.X, D.FiniteDimensionalStarCondition y ↔ D.sd y = 0) ∧
  ∀ U y, D.IntegralIdentityLogCondition U y → y ∈ closure {x ∈ D.submoduleSubmodule U y | D.FiniteDimensionalStarCondition x}
def RelBoundSubmoduleSubmoduleCondition_2 : Prop := ∀ (D : Dt) P (c : ℝ) N, 0 < c → {U | D.MatrixSubmoduleCondition U N ∧ ∃ y, D.KillingFormToSubmoduleCondition P c y ∧ D.SubSubmoduleCondition U y}.Finite
def RelBoundSubmoduleSubmoduleCondition : Prop := ∀ (D : Dt) P (c : ℝ) U y, 0 < c → D.SubSubmoduleCondition U y → (D.relBound_6 (D.submoduleSubmodule U y) {x | D.KillingFormToSubmoduleCondition P c x}).Finite
def IsCompactRelBoundCondition : Prop := ∀ (D : Dt) U y, D.SubSubmoduleCondition U y → (∀ K ⊆ D.X, IsCompact K → (D.relBound_6 (D.submoduleSubmodule U y) K).Finite) ∧
  ∀ M U' y', D.SubSubmoduleCondition U' y' → D.submoduleSubmodule U' y' ⊆ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) → ∃ γ ∈ D.subMembership M, D.submoduleSubmodule U' y' ⊆ arithmeticAction γ '' D.submoduleSubmodule U y
def IsOpenSubmoduleSubmoduleCondition : Prop := ∀ (D : Dt) U y (O : Set (MatrixMvPolynomialCondition D.n ℝ)), D.SubSubmoduleCondition U y → IsOpen O → (O ∩ D.submoduleSubmodule U y).Nonempty →
  ∃ x ∈ O, D.GeneralPositionImpl (D.submoduleSubmodule U y) x
def addSubgroupToAffine : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → ∀ γ ∈ D.subMembership 3, ∀ y'' u'',
  C.SrcTgtCoreConditionToRData σ (arithmeticAction γ y) y'' u'' → ∃ β ∈ D.subMembership 3, y'' = arithmeticAction β y' ∧ ∀ N, 0 < N → expSym N (u'' N * γ.1) (β.1 * u N)
def MvPolynomialAlgebraicNumbers : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u M, C.SrcTgtCoreConditionToRData σ y y' u → 0 < M → 3 ∣ M →
  SiegelModularVarieties.F.SubInfinitePlaceBasicTagCases D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ M)) (C.CoreConditionGeneralPosition σ u M)
def C2Impl : Prop := ∀ (D : Dt) U y, ∀ β ∈ D.subMembership 3, D.valuationPrimes U y → arithmeticAction β '' D.submoduleSubmodule U y = D.submoduleSubmodule U y →
  U.map (algebraMapIffMul β).mulVecLin = U ∧ ∀ z ∈ D.cenImpl U, algebraMapIffMul β *ᵥ z = z
def fEqFinrank : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u U U', C.SrcTgtCoreConditionToRData σ y y' u → SupportMonomialCondition u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ hGt_10, SupportMonomialCondition u U hGt_10 → SupportMonomialCondition u U (U' ⊓ hGt_10)) ∧
  SupportMonomialCondition u (D.aevalEqPolynomial U) (D.aevalEqPolynomial U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → SupportMonomialCondition u (D.cenImpl U) (D.cenImpl U'))
def logHeightDistinct : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ x' x u U y B, C.SrcTgtCoreConditionToRData σ x' x u → D.SubSubmoduleCondition U y → x' ∈ B → B ⊆ D.X → D.MvPolynomialEvalCondition_6 B →
  (∀ b ∈ B, ∃ z ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y), C.CoreConditionGeneralPosition σ u 3 b z) →
    ∃ γ ∈ D.subMembership 3, x ∈ arithmeticAction γ '' D.submoduleSubmodule U y ∧ C.GeneralPositionArithmeticAction σ u B (arithmeticAction γ '' D.submoduleSubmodule U y)
def matrixLeSubmodule : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ x' x u U U' B, C.SrcTgtCoreConditionToRData σ x' x u → D.valuationPrimes U x → D.GeneralPositionImpl (D.submoduleSubmodule U x) x →
  x' ∈ B → C.GeneralPositionArithmeticAction σ u B (D.submoduleSubmodule U x) → D.valuationPrimes U' x' → D.MonoFamIsClosedIInterData B U' → SupportMonomialCondition u U' U
def TorsionValuationSubringCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u U, C.SrcTgtCoreConditionToRData σ y y' u → D.valuationPrimes U y → ∃ U', D.valuationPrimes U' y' ∧
  SupportMonomialCondition u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.minpolyIdentity U' y' = D.minpolyIdentity U y ∧ C.GeneralPositionArithmeticAction σ u (D.submoduleSubmodule U y) (D.submoduleSubmodule U' y')
def ElimReindexCondition : Prop := ∀ (D D' : Dt), ∃ (E : Dt) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData), ∃ P : E.BaseBaseIsAlgebraicYData,
    ∀ σ x y u x' y' u', C.SrcTgtCoreConditionToRData σ x y u → C'.SrcTgtCoreConditionToRData σ x' y' u' → P.SrcTgtCoreConditionToRData σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def YPairCondition : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) σ α y y' y'' u u'', D.subsemiringDep D' α → C.SrcTgtCoreConditionToRData σ y y' u →
  C'.SrcTgtCoreConditionToRData σ (matrixInProof_4 α *ᵥ y) y'' u'' → ∃ β, D.subsemiringDep D' β ∧ SrcSubMembershipConstSrcData u u'' α β ∧ y'' = matrixInProof_4 β *ᵥ y'
def NumberFieldSubfieldCondition_2 : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → ∃ α, D.subsemiringDep D α ∧ matrixInProof_4 α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.cenImpl (D.subDep y)) ∧ ∃ P : Polynomial ℂ, D.ofRealIdentity_2 y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def UltrafilterDerivationCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ α β y y' u, D.subsemiringDep D α → D.subsemiringDep D β → matrixInProof_4 α *ᵥ y = y → matrixInProof_4 β *ᵥ y' = y' →
  C.SrcTgtCoreConditionToRData σ y y' u → SrcSubMembershipConstSrcData u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.natDegreeNeEval_2 y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.natDegreeNeEval_2 y').charpoly
def CardMvPolynomialCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → D.FiniteDimensionalStarCondition y → D.FiniteDimensionalStarCondition y' ∧ SupportMonomialCondition u (D.subDep y) (D.subDep y')
def LinearMapRangeCondition : Prop := ∀ g, ∃ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) (π : SiegelModularVarieties.Pt g → MatrixMvPolynomialCondition D.n ℝ),
  (∀ A, SiegelModularVarieties.SubringIsHomogeneousOneData A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = zeroLocusGt b) ↔ ∃ B, ρ a = SiegelModularVarieties.derivationInProof B) ∧
  (∀ τ ∈ SiegelModularVarieties.pNeEval g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' v → SiegelModularVarieties.CoreCondition 3 (v 3) 1 →
    ∃ u, C.SrcTgtCoreConditionToRData σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, SiegelModularVarieties.derivationInProof A = ρ (zeroLocusGt a) → SiegelModularVarieties.derivationInProof B = ρ (zeroLocusGt (u N *ᵥ a)) →
      SiegelModularVarieties.CoreCondition N (v N * A) (B * v N)
def LieArithmeticActionCondition : Prop := BaseCondition fun D M _ _ θ => M = 3 → (∀ S, D.subMembershipSubalgebra S ↔ ∃ U y, D.IntegralIdentityLogCondition U y ∧ S = fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.subMembershipSubalgebra S ∧ p ∈ S} (D.lieMvPolynomial p) ∧ SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (D.lieMvPolynomial p) = D.sd p ∧
    ∀ N, D.LieMvPolynomialCondition (D.lieMvPolynomial p) N ↔ ∃ U, D.IntegralIdentityLogCondition U p ∧ D.minpolyIdentity U p = D.sd p ∧ D.MatrixSubmoduleCondition U N
def LieCastCondition : Prop := ∀ (D : Dt) U U' N v (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ), D.MetricBallCondition y → SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w) → MvPolynomialMetricCondition 1 (existsNeZeroInjective w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.AddSubmonoidFormIsHomogeneousData U N v → D.IntegralIdentityLogCondition U (y 0) → D.SubSubmoduleCondition U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.submoduleSubmodule U' (y 0) ∧ D.DifferentiableOnIccCondition (w t) (y t)) →
    MvPolynomialMetricCondition (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def T2Impl : Prop := BaseCondition fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ),
  SiegelModularVarieties.F.ClosedImpl D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V → D.MetricBallCondition y → SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w) → MvPolynomialMetricCondition 1 (existsNeZeroInjective w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.AddSubmonoidFormIsHomogeneousData U N v → D.IntegralIdentityLogCondition U (y 0) → D.minpolyIdentity U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.DifferentiableOnIccCondition (w t) (y t)) → SiegelModularVarieties.F.ClosedConditionDimCondition D.X θ D.lieMvPolynomial V (y 0)
end F

end PureShimura
