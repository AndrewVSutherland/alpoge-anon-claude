import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopCanonicalHeightsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}
def BsImpl (P : Pt e) (b : FlipCondition e.s.N e.K) (γ : FlipCondition D.n (expAevalIdentity p)) : Prop :=
  P.a = 1 ∧ (∃ h ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, IsUnit h ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ h ∧ intermediateFieldMatrix P h b) ∧ b.map e.σ = b ∧ γ ∈ existsSingle D p 3 ∧
    numberFieldHeight e.v.σ P (P.existsDetNatAbs γ) ∧ ∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ
def SSImpl {n : ℕ} {F : Type} [Field F] (g : FlipCondition n F) : Prop := (minpoly F g).Separable
def PpImpl (P : Pt e) (γ η : FlipCondition D.n (expAevalIdentity p)) (j : FlipCondition e.s.N e.K) : Prop := mvPolynomialInProof_2 P η j ∧ η * γ = γ * η ∧
  ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1
def isAdicCompleteIdeal_2 {n : ℕ} (p : ℕ) (a : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n (expAevalIdentity p) := fun i _ => (a i : ℚ_[_])
def FlipConditionCondition_3 (D : Dt) (q : {q : Nat.Primes // q.1 ≠ p}) (η : FlipCondition D.n (expAevalIdentity p)) : Prop := ∀ m : ℕ, 0 < m → ∀ a b,
  (η ^ m).map (· q) *ᵥ a = a → (η ^ m).map (· q) *ᵥ b = b → ad D.L _ a *ᵥ b = 0
def ValuationConditionSubfieldCondition_2 {n : ℕ} (N : ℕ) (η : FlipCondition n (expAevalIdentity p)) : Prop := 0 < N ∧ ∃ d : ℕ, 0 < d ∧ ∀ k, SubfieldCoprimeCondition 1 ((d : expAevalIdentity p) • ((N : expAevalIdentity p) • η) ^ k) 0
def SubringBaseCondition : Prop := SubgroupTopCondition_2 fun {_ C _ _} e _ => ∀ y u, MulFinTwoEtaFinTwoTheory.ValuationCondition C e.v y → C.SrcTgtCoreConditionToRData e.v.σ y y u →
  ∃ E b γ, subfieldInProof_3 u γ ∧ BsImpl (⟨y, 1, E⟩ : Pt e) b γ
def MvPolynomialAnalyticOnNhdCondition : Prop := SubgroupTopCondition_2 fun {_ _ p _} e c => ∀ (P : Pt e) b γ, BsImpl P b γ → TopIsAlgebraicCondition P γ ∧
  (∀ η j, mvPolynomialInProof_2 P η j → (∀ η' j', mvPolynomialInProof_2 P η' j' → mvPolynomialInProof_2 P (η * η') (j * j') ∧ (η = η' ↔ j = j')) ∧ (η * γ = γ * η →
    j ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring ∧ j.map e.σ = j ∧ j * b = b * j ∧ ∃ m, 0 < m ∧ m ≤ p ^ c ∧ PpImpl P γ (η ^ m) (j ^ m))) ∧
  ∀ η ∈ e.subfieldOneMem, KillingFormToSubmoduleCondition P (P.existsDetNatAbs η) → ∃ j, mvPolynomialInProof_2 P η j
def IntermediateFieldMatrixCondition : Prop := SubgroupTopCondition_2 fun e _ => ∀ (P : Pt e) b γ, BsImpl P b γ → ∀ q, SSImpl (γ.map (· q))
def IntermediateFieldMatrixCondition_2 : Prop := SubgroupTopCondition_2 fun e _ => ∀ (P : Pt e) b γ, BsImpl P b γ → SSImpl b ∧ ∀ η j, PpImpl P γ η j → SSImpl j
def intermediateFieldInProof (D : Dt) (t : MatrixMvPolynomialCondition D.n ℤ) (θ : FlipCondition D.n ℚ) (N : ℕ) : Prop := matrixInProof_3.DenEqvCondition D D N θ ∧ θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (zeroLocusGt t)} ∧
  ∀ m : ℕ, 0 < m → ad D.L ℚ (zeroLocusGt t) ∈ Algebra.adjoin ℚ {θ ^ m} ∧ ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0
def IntermediateFieldPrimesCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y ∈ D.X, ∀ (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ), (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 →
  ∃ θ, ∃ N ≤ (B + 2) ^ c, intermediateFieldInProof D t θ N
def OfFunCondition_2 : Prop := SubgroupTopCondition_2 fun {D C p _} e c => ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (P : Pt e) b γ u, 2 < q.1.1 → BsImpl P b γ →
  C.SrcTgtCoreConditionToRData e.v.σ P.y P.y u → subfieldInProof_3 u γ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D q.1.1 P.y → expSym q.1.1 (u q.1.1) 1 →
  (∃ η ∈ e.subfieldOneMem, KillingFormToSubmoduleCondition P (P.existsDetNatAbs η) ∧ η * γ = γ * η ∧ FlipConditionCondition_3 D q η) ∧ ∀ t θ N, Nat.Coprime N p → intermediateFieldInProof D t θ N →
    ad D.L ℝ P.y *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 → MulFinTwoEtaFinTwoTheory.CoeffEvalCondition q.1.1 u t → ∃ η ∈ e.subfieldOneMem, KillingFormToSubmoduleCondition P (P.existsDetNatAbs η) ∧ η * γ = γ * η ∧ FlipConditionCondition_3 D q η ∧
      η *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) ∧ ValuationConditionSubfieldCondition_2 ((q.1.1 * N) ^ (q.1.1 * N * p) ^ c) η ∧ ∃ j, IsUnitMvPolynomialCondition ((q.1.1 * N) ^ j) η
def TorsionPointsIsOfFinAddOrder : Prop := CharZeroCondition_3 fun e _ => ∀ (b : FlipCondition e.s.N e.K) (s : Finset (FlipCondition e.s.N e.K)), b ∈ ChevalleyGroups.G e.H ⊤ ⊤ → SSImpl b → b.map e.σ = b →
  (∀ j ∈ s, j ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring ∧ SSImpl j ∧ j.map e.σ = j ∧ j * b = b * j ∧ (∀ j' ∈ s, j * j' = j' * j) ∧
    ∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) → ∃ ϱ, e.DimFinrankCondition ⊤ ϱ ∧ e.DetTopCondition ϱ b ∧ ∀ j ∈ s, e.DetTopCondition ϱ j
structure ValuationSubringEquivPermToLexData (Y : ℕ → Pt e → FlipCondition e.s.N e.K → Pt e → Prop) (c : ℕ) (Λ : ChevalleyGroups.LtImpl e.l) (P : Pt e) (b : FlipCondition e.s.N e.K)
    (γ : FlipCondition D.n (expAevalIdentity p)) (ϱ : FlipCondition e.s.N ℂ) (N f : ℕ) (h₁ : FlipCondition e.s.N e.K) (Q Z : Pt e) (Δ : ValuationAlgebraMapNatTraceDualData Λ Q) : Prop where
  y : Y N P h₁ Q ∧ e.Xb Λ e.μ b h₁
  on : Z.a ∈ existsSingle D p 3 ∧ ∃ ev g, Δ.subringInProof_3 (p ^ (-1 / c : ℝ)) Z ev g
  unit : ∃ c x h, RelativeInequalityAt Z c x h ∧ Lie.IsUnitCondition e.H.L h
  fix : ∀ η j, PpImpl P γ η j → e.DetTopCondition ϱ j → Eq (Z.existsDetNatAbs η) (Z.finrankIdentity j)
  frob : 0 < f ∧ f ≤ p ^ c ∧ f ∣ SubgroupZModCondition.natDegreeBound c p ∧ ∀ i, ∃ u u', C.SrcTgtCoreConditionToRData (e.v.σ ^ (f * i)) Z.y Z.y u ∧ subfieldInProof_3 u u' ∧
    u' * Z.a = Z.a * γ ^ (f * i)
def PolynomialMonotoneCondition : Prop := SubgroupTopCondition_2 fun {_ _ p _} e c => ∀ c₀ Y, submoduleInProof_94 e c₀ Y → ∀ Λ P b γ ϱ (B : ℕ), BsImpl P b γ → e.Xb Λ e.μ b 1 → e.DimFinrankCondition Λ ϱ →
  e.DetTopCondition ϱ b → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ f h₁ Q Z Δ, ValuationSubringEquivPermToLexData Y c Λ P b γ ϱ (c * (B + 1)) f h₁ Q Z Δ
def SubringCharZeroCondition_3 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ (Z : Pt e) c x h η j q, RelativeInequalityAt Z c x h → Lie.IsUnitCondition e.H.L h → η ∈ e.subfieldOneMem →
  j ∈ ChevalleyGroups.G e.H ⊤ ⊤ → Eq (Z.existsDetNatAbs η) (Z.finrankIdentity j) →
  FlipConditionCondition_3 D q η → ∃ 𝔱 δ d, DetTopCondition_2 D 𝔱 Z.y ∧ DetTopCondition D 𝔱 δ ∧ Nat.Coprime d p ∧ matrixInProof_3.DenEqvCondition D D d δ ∧ matrixInProof_10 p δ * Z.a = Z.a * η ∧
    e.C j * Z.E = Z.E * matrixInProof_3.idealEqFinrank δ ∧ (∀ a, δ *ᵥ a = a → a ∈ 𝔱) ∧ D.n ≤ ((η - 1).map (· q)).rank + Module.finrank ℚ 𝔱 ∧
    (∀ g ∈ e.subfieldOneMem, g * η = η * g → ∀ a ∈ 𝔱, (Z.a * g) *ᵥ Z.a⁻¹ *ᵥ isAdicCompleteIdeal_2 p a = isAdicCompleteIdeal_2 p a) ∧
    ∀ ϱ, e.DimFinrankCondition ⊤ ϱ → e.DetTopCondition ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) ∧
      ∀ j' ∈ ChevalleyGroups.G e.H ⊤ ⊤, j'.map e.σ = j' → j' * j = j * j' → e.DetTopCondition ϱ j'

def subInProof_11 (D : Dt) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Set (MatrixMvPolynomialCondition D.n ℂ) := {a | ad D.L ℂ (fun i => (t i : ℂ)) *ᵥ a = 0 ∧
  ∀ x ∈ D.submoduleSubmodule U y, D.pm x *ᵥ a ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 U : Set (MatrixMvPolynomialCondition D.n ℝ)))}
def MvPolynomialTotalDegreeCondition_22 (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (Λ : ChevalleyGroups.LtImpl e.l) (P : Pt e) : Prop :=
  P.E.mulVec '' subInProof_11 D U t P.y = {a | ∀ i, a i ≠ 0 → e.H.wt i ∈ Λ}
def GeneralPositionImpl (D : Dt) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.IntegralIdentityLogCondition U y ∧ zeroLocusGt t ∈ U ∧
  (∀ a ∈ U, ad D.L ℚ (zeroLocusGt t) *ᵥ a = 0) ∧ (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 →
    ad D.L ℚ a *ᵥ b = 0) ∧ ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def SubgroupCondition_2 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → Lie.SubmoduleColIdentityCondition D.L → ∀ (g : subgroupInProof_12 D (S.C D)) (ζ : ℂ), IsAlgebraic ℚ ζ → ∃ c : ℕ,
  ∀ y k η U t (B : ℕ), (S.C D).subalgebraInProof k y →
  (S.C D).DerivationMvPolynomialCondition k y η → GeneralPositionImpl D U t y → D.MatrixSubmoduleCondition U B → (∀ i, |t i| ≤ B) → ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁),
    0 < r ∧ ζ ∈ k₁ ∧ Real.log r ≤ (Module.finrank ℚ k + η + B + 2) ^ c ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧ ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D (S.C D) p), e.tosubgroupInProof_12 = g → ¬ p ∣ r →
      (∀ a ∈ k₁, e.v.σ a = a) → MulFinTwoEtaFinTwoTheory.ValuationCondition (S.C D) e.v y ∧ ∀ (P : Pt e) b γ, P.y = y → BsImpl P b γ →
        ∃ E b' Λ, BsImpl (⟨y, 1, E⟩ : Pt e) b' γ ∧ MvPolynomialTotalDegreeCondition_22 U t Λ (⟨y, 1, E⟩ : Pt e)
def GeneralPositionSubmoduleCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ U t Λ (P : Pt e) b γ η j ϱ, GeneralPositionImpl D U t P.y → MvPolynomialTotalDegreeCondition_22 U t Λ P → BsImpl P b γ → PpImpl P γ η j →
  η *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) → (∀ a ∈ U, η *ᵥ isAdicCompleteIdeal_2 p a ∈ Submodule.span (expAevalIdentity p) (isAdicCompleteIdeal_2 p '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))) →
  e.DimFinrankCondition ⊤ ϱ → e.DetTopCondition ϱ b → e.DetTopCondition ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) →
  (∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) ∧ ∃ realInProof_38, e.DimFinrankCondition Λ realInProof_38 ∧ ∀ g, e.DetTopCondition ϱ g → e.DetTopCondition realInProof_38 g
def CoeffWeightedHomogeneousComponent (C : D.BaseBaseIsAlgebraicYData) (v : MatrixSubmoduleArithmeticAction p) (j a : ℕ) : Prop := ∃ k : ℕ, (∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) ∧ ∀ α, matrixInProof_3.DenEqvCondition D D (p ^ j) α →
  ∀ y ∈ D.X, ∀ y' ∈ D.X, SubgroupZModCondition.dNotMemAdjoin C v (matrixInProof_3.algebraicIndependentEqZero α y) * (v.ν (D.castGt (matrixInProof_3.idealEqFinrank α) y') ^ k * SubgroupZModCondition.dNotMemAdjoin C v y') ≤
    p ^ a * (SubgroupZModCondition.dNotMemAdjoin C v (matrixInProof_3.algebraicIndependentEqZero α y') * (v.ν (D.castGt (matrixInProof_3.idealEqFinrank α) y) ^ k * SubgroupZModCondition.dNotMemAdjoin C v y))
def ValuationSubringIsHomogeneous_4 : Prop := SubgroupTopCondition_2 fun {_ C _ _} e _ => ∀ j, ∃ a, CoeffWeightedHomogeneousComponent C e.v j a
def AffineHeightSubfieldCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → Lie.SubmoduleColIdentityCondition D.L → ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (v : MatrixSubmoduleArithmeticAction p) j, c < p →
  CoeffWeightedHomogeneousComponent (S.C D) v j ((j * p + 2) ^ c)
def BasisIntermediateFieldCondition : Prop := SubgroupTopCondition_2 fun {D C p _} e c => ∀ c₀ c₁ Y U t Λ P b γ ϱ N f h₁ Q Z Δ a, 0 < c₀ → 0 < c₁ → submoduleInProof_94 e c₀ Y →
  GeneralPositionImpl D U t P.y → MvPolynomialTotalDegreeCondition_22 U t Λ P →
  BsImpl P b γ → (∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, b = k * e.H.finrankEqSubmodule e.μ e.ϖ) → ValuationSubringEquivPermToLexData Y c₁ Λ P b γ ϱ N f h₁ Q Z Δ → CoeffWeightedHomogeneousComponent C e.v (2 * N) a →
  ∃ x ∈ D.submoduleSubmodule U P.y, ∃ (w : ℕ → memPts D.n) (w' : FlipCondition D.n (expAevalIdentity p)) (E : subringInProof_4 e), w' ∈ existsSingle D p 3 ∧ subfieldInProof_3 (fun M => (w M).1) w' ∧
    SubgroupEquivSubmoduleCondition (p ^ (2 * N)) ⟨x, w'⁻¹, E⟩ Z ∧ ∀ M, subringInProof p M → (w M ∈ D.subMembership 3 ∧ (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, isAlgebraicIff (w M).1 *ᵥ a ∈ U) ∧
      ∀ E', (c₀ * c₁ * (a + 1) * p ^ (N + 1)) ^ c ≤ E' →
        SubgroupZModCondition.MatrixTranslateIsSymmPhaseCases C e.v E' M P.y (arithmeticAction (w M) x) ∧ SubgroupZModCondition.MatrixTranslateIsSymmPhaseCases C e.v E' M (arithmeticAction (w M) x) P.y

end PureShimura.PadicFrobenius
