import P.PureShimuraVarieties.SymplecticEmbeddings.IsKillingLieAlgebra
import P.PureShimuraVarieties.LieLattices.Ext
import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix Complex
open Lie (colIdentity)
open E (snocLast DualCondition PushLamCondition)

structure valuationSubringInProof (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def subfieldInProof_3 {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def ValuationSubringIdealCondition (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (k : snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) {l : ℕ} [Fact l.Prime] (P : valuationSubringInProof l)
def zzImpl : CoeffConstantZeroCondition D.n := D.subDep y ⊓ D.cenImpl (D.subDep y)
def canonicalHeights_2 : subringInProof_5 D.n ℂ := Submodule.span ℂ {z | ∃ u g x, DualCondition C k y u ∧ subfieldInProof_3 u g ∧ submoduleInProof_23 g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def ssImpl : subringInProof_5 D.n ℂ := integralBound (D.aevalEqPolynomial (D.subDep y)) ⊓ (canonicalHeights_2 C k y P ⊔ integralBound (zzImpl y))
variable (U : CoeffConstantZeroCondition D.n)
def subMembershipSubalgebra {m : ℕ} (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ) : Prop := ∀ x ∈ integralBound U, (∀ x' ∈ integralBound U, σ (colIdentity D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.natDegreeNeEval_2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def ProjectiveVarietiesCondition_5 (𝔢 : CoeffConstantZeroCondition D.n) : Prop := PushLamCondition D 𝔢 y ∧ D.valuationPrimes U y ∧ 𝔢 ⊔ U = D.aevalEqPolynomial (D.subDep y) ∧ 𝔢 ≤ D.cenImpl U ∧
  ∃ (m : ℕ) (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ ∧ Set.InjOn σ (integralBound U)
variable {g : ℕ} (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : MatrixMvPolynomialCondition D.n R) : SiegelModularVarieties.matrixSymplecticGroup g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure subfieldInProof_2 (τ : SiegelModularVarieties.Pt g) (i : SiegelModularVarieties.matrixSymplecticGroup g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ SiegelModularVarieties.SubringIsHomogeneousOneData i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (comapIdentity (isAdicCompleteIdeal x))) p = 0
  ofRealIdentity : ∀ a ∈ submoduleInProof_2 U, y - a ∈ submoduleInProof_2 (D.cenImpl U) → SiegelModularVarieties.ofRealIdentity τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, SiegelModularVarieties.toR i}
def OverValuationCondition (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), ValuationSubringIdealCondition r a
def InsertUnionCondition (u : ℕ → FlipCondition D.n ℤ) (v : ℕ → SiegelModularVarieties.matrixSymplecticGroup g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : SiegelModularVarieties.matrixSymplecticGroup g ℤ),
  zeroLocusGt a ∈ U → zeroLocusGt b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → SiegelModularVarieties.derivationInProof A = (d : ℚ) • ρ (zeroLocusGt a) →
    SiegelModularVarieties.derivationInProof B = (d : ℚ) • ρ (zeroLocusGt b) → SiegelModularVarieties.CoreCondition N (v N * A) (B * v N)
end
variable (S : EvenAevalIdentityValuationData)
def CharZeroCondition_3 (Q : ∀ (D : Dt) (_ : MatrixMvPolynomialCondition D.n ℝ) (_ : snocLast) (l : ℕ) [Fact l.Prime], valuationSubringInProof l → Prop) : Prop :=
  ∀ (D : Dt) y k (l : ℕ) [Fact l.Prime] (P : valuationSubringInProof l), (S.C D).subalgebraInProof k y → Q D y k l P
def Pt (Q : ∀ D : Dt, MatrixMvPolynomialCondition D.n ℝ → snocLast → ℝ → Prop) : Prop := ∀ D U₀, Top.SubmoduleForAllDataCondition D U₀ → ∃ c : ℕ, ∀ y ∈ submoduleInProof_2 U₀, ∀ k η,
  (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def IntegralBoundSubDepCondition {D : Dt} (y : MatrixMvPolynomialCondition D.n ℝ) (V : subringInProof_5 D.n ℂ) : Prop := V ≤ integralBound (D.subDep y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → MatrixMvPolynomialCondition D.n ℂ)
  (ω : Fin s → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ integralBound (zzImpl y), colIdentity D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ integralBound (zzImpl y) ⊓ (V ⊔ integralBound (D.aevalEqPolynomial (D.subDep y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ integralBound (zzImpl y), ∑ i, m i * ω i z = 0

def TopCanonicalHeightsCondition : Prop := CharZeroCondition_3 S fun D y k _ _ P => Top.CastAddCondition D → D.FiniteDimensionalStarCondition y → IntegralBoundSubDepCondition y (canonicalHeights_2 (S.C D) k y P)

def ValuationSubringComapCondition : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (valuationSubringInProof l) ∧ ∀ (P : valuationSubringInProof l) (τ : ℂ ≃+* ℂ), ∃ v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def CastGtCardCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, ProjectiveVarietiesCondition_5 y U 𝔢) ∧ D.subDep y = zzImpl y ⊔ D.aevalEqPolynomial (D.subDep y) ∧
  integralBound (zzImpl y) ≤ Submodule.span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, ProjectiveVarietiesCondition_5 y U 𝔢 → SubColIdentityCondition D.L (integralBound 𝔢) ∧ SubColIdentityCondition D.L (integralBound U) ∧
    ∀ N N' N'', D.MatrixSubmoduleCondition (zzImpl y) N → D.MatrixSubmoduleCondition 𝔢 N' → D.MatrixSubmoduleCondition U N'' → D.EncArrTopEncData y (N * N' * N'')
def SubfieldOverCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y U 𝔢, ProjectiveVarietiesCondition_5 (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : SiegelModularVarieties.Pt g), ∃ i r, subfieldInProof_2 y U ρ τ i ∧ OverValuationCondition U ρ r
def Over {g : ℕ} (k : snocLast) (τ : SiegelModularVarieties.Pt g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v
def SubmoduleAdjoinCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (k : snocLast) (τ : SiegelModularVarieties.Pt g) (𝔩 : SiegelModularVarieties.Lie g), Over k τ → SiegelModularVarieties.valuationPrimes 𝔩 τ → 𝔩 ≤ SiegelModularVarieties.subDep τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ SiegelModularVarieties.MatrixSubmoduleCondition (𝔩 : Set (SiegelModularVarieties.matrixSymplecticGroup g ℚ)) b ∧ ∀ A, SiegelModularVarieties.derivationInProof A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ w = v N},
      SiegelModularVarieties.CoreCondition N (b • A) B
def SubalgebraSubfieldCondition : Prop := ∀ (D : Dt) g, ∃ c : ℕ, ∀ y k U N ρ (τ : SiegelModularVarieties.Pt g) i r, (S.C D).subalgebraInProof k y → subfieldInProof_2 y U ρ τ i → OverValuationCondition U ρ r → D.MatrixSubmoduleCondition U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : SiegelModularVarieties.Pt g'), ∃ i', ∃ k' : snocLast, subfieldInProof_2 y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, zeroLocusGt a ∈ U → ∃ A, SiegelModularVarieties.derivationInProof A = (c.factorial : ℚ) • ρ' (zeroLocusGt a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).SrcTgtCoreConditionToRData σ y y u → ∃ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ' τ' v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ InsertUnionCondition U ρ' u v
def CanonicalHeightsLieCondition : Prop := CharZeroCondition_3 S fun D y k _ _ P => IntegralBoundSubDepCondition y (canonicalHeights_2 (S.C D) k y P) ∧ Lie.Sub D.L (canonicalHeights_2 (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → canonicalHeights_2 (S.C D) k' y P = canonicalHeights_2 (S.C D) k y P
def SubfieldSubringCondition : Prop := CharZeroCondition_3 S fun D y k _ _ P => ∀ U 𝔢, ProjectiveVarietiesCondition_5 y U 𝔢 → let 𝔰 := ssImpl (S.C D) k y P
  SubColIdentityCondition D.L 𝔰 ∧ 𝔰 ≤ canonicalHeights_2 (S.C D) k y P ∧ (∀ a, CommuteIsHomogeneousCondition D.L a (integralBound (zzImpl y) ⊔ integralBound 𝔢 ⊔ 𝔰) → CommuteIsHomogeneousCondition D.L a (integralBound U)) ∧
    ∀ m (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ → ∀ x ∈ integralBound U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(integralBound U ⊓ (𝔰 ⊔ integralBound 𝔢)))
def TorsionPointsIsOfFinAddOrder : Prop := Pt S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ ValuationSubringIdealCondition b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : valuationSubringInProof l), l ≠ p → ∃ e,
    DimFinrankCondition D.L P.O b (integralBound (zzImpl y)) (ssImpl (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def ContainsSpecialLinearNcardCondition : Prop := Pt S fun _ y _ X => ∀ U 𝔢 g ρ (τ : SiegelModularVarieties.Pt g), ProjectiveVarietiesCondition_5 y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, OverValuationCondition U ρ r ∧ (r : ℝ) ≤ X
def SubmoduleValuationSubringCondition : Prop := Pt S fun D y _ X => ∃ N, D.MatrixSubmoduleCondition (zzImpl y) N ∧ (N : ℝ) ≤ X
def AddSubgroupFamCondition : Prop := Pt S fun D y _ X => ∀ U 𝔢, ProjectiveVarietiesCondition_5 y U 𝔢 → ∃ N, D.MatrixSubmoduleCondition U N ∧ (N : ℝ) ≤ X

def SubgroupZModYUConditionCondition : Prop := LieAlgebraIsKillingCondition → DifferentiableBoundCondition → CoreConditionCondition → AdelicGaloisAction.ValuationPrimesExpSymCondition → SubalgebraSubfieldCondition S
def YUConditionSubgroupZModCondition : Prop := EncArrCondition → LieValuationPrimesCondition_2 → YUCondition → CoreConditionSpanInsertCondition → AdelicGaloisAction.ValuationPrimesExpSymCondition → Top.MatrixSubmoduleCondition_3 → TopCanonicalHeightsCondition S → CanonicalHeightsLieCondition S
def SubringContainsSpecialLinear_7 : Prop := LieAlgebraIsKillingCondition → SubmoduleSpanCondition_45 → NumberFieldSubringCondition → EncArrCondition → ValuationSubringComapCondition → CastGtCardCondition → SubfieldOverCondition → SubmoduleAdjoinCondition → CoreConditionCondition → AdelicGaloisAction.DerivationCondition_3 → MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S → E.ratFuncAlgebraicClosure S → SubalgebraSubfieldCondition S →
  CanonicalHeightsLieCondition S → SubfieldSubringCondition S
def SubmoduleYPairConditionCondition : Prop := EncArrCondition → E.EqvSymCondition → E.PrimeMatrixCondition_10 → MulFinTwoEtaFinTwoTheory.TopPrimeCondition → E.NumberFieldPrimeCondition S → E.SubalgebraNumberFieldCondition S → E.SubMembershipValuationCondition S → E.SubmoduleValuationSubringCondition S → CastGtCardCondition → CanonicalHeightsLieCondition S → SubfieldSubringCondition S → TorsionPointsIsOfFinAddOrder S
def CompleteSpaceCondition_2 : Prop := LieAlgebraIsKillingCondition → ValuationSubringComapCondition → SubfieldSubringCondition S → TorsionPointsIsOfFinAddOrder S → ContainsSpecialLinearNcardCondition S
def ExtCondition : Prop := ValuationSubringComapCondition → CastGtCardCondition → TorsionPointsIsOfFinAddOrder S → SubmoduleValuationSubringCondition S
def AddSubgroupCondition_9 : Prop := ValuationSubringComapCondition → CastGtCardCondition → SubfieldOverCondition → SubmoduleAdjoinCondition → IsCompactSpanBoundCondition → AdelicGaloisAction.ValuationPrimesExpSymCondition → E.subalgebraInProof_25 S → SubalgebraSubfieldCondition S → SubfieldSubringCondition S → TorsionPointsIsOfFinAddOrder S → ContainsSpecialLinearNcardCondition S → AddSubgroupFamCondition S
def FullConditionSubmonoidCondition : Prop := CastGtCardCondition → E.subalgebraInProof_25 S → SubmoduleValuationSubringCondition S → AddSubgroupFamCondition S → Top.SubmoduleCondition_17 S

end PureShimura.BinaryPolynomialImpl
