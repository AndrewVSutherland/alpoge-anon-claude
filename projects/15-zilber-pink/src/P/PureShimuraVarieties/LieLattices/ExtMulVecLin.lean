import P.PureShimuraVarieties.LieLattices.Ext
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly
import P.PureShimuraVarieties.LieLattices.CutOutInWeight
import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Complex NumberField Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof ValuationLamCondition MatrixTranslateIsSymmPhaseCases)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
open InvariantKernel (PlaceValuationIdentityCondition matrixInProof_8)
open E hiding NumberFieldPrimeCondition SubmoduleValuationSubringCondition ContainsSpecialLinearCardCondition_2 SubalgebraValuationPrimesCondition MatrixSubmoduleCondition_3 Ext ExtCondition AddSubgroupCondition_6 ExtSubringCondition ExtCondition_2 ExtSubmoduleFieldCondition_2 ratFuncAlgebraicClosure subringInProof_36 AlgEtaleCoordinatesCondition submoduleInProof_6 SubmoduleLiftCondition
open Top (CastAddCondition SubmoduleForAllDataCondition)
variable (S : EvenAevalIdentityValuationData)

def NumberFieldPrimeCondition : Prop := ∀ D, Top.CastAddCondition D → ∃ c n : ℕ, ∀ y k η, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u → expSym N (u N) 1
def MatrixSubmoduleCondition_3 : Prop := ∀ D₁ : Dt, IsStarProjectionCondition D₁ → (¬ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D₁.L D₁.y₀ g m)) →
  ∃ (D : Dt) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), SubmoduleForAllDataCondition D (LinearMap.range ι.mulVecLin) ∧ PlaceValuationIdentityCondition D ∧ PrimeMatrixCondition D₁ D ι 1 X
def SubmoduleValuationSubringCondition : Prop := ∀ D, Top.CastAddCondition D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : MatrixSubmoduleArithmeticAction p) y γ, ToMonoidHomUnderTheory.affineHeightIdeal v → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y → expSym r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  MulFinTwoEtaFinTwoTheory.ValuationCondition (S.C D) v y → (S.C D).SrcTgtCoreConditionToRData v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → memPts D.n) (δ η : FlipCondition D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, aevalIff_2 η x = x) ∧ (∃ j, MvPolynomialIsHomogeneousCondition_2 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, subringInProof p M → w M ∈ D.subMembership 3 ∧ (∀ M', subringInProof p M' → M ∣ M' → expSym M (w M).1 (w M').1) ∧
      Eqv p M (isAlgebraicIff (w M).1 * δ) (isAlgebraicIff (γ M ^ e * (w M).1))
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → MvPolynomialIsHomogeneousCondition_2 N δ → x ∈ D.X → (∀ y ∈ D.X, aevalIff_2 δ y = y ↔ y = x) →
  ∃ k, (S.C D).subalgebraInProof k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).DerivationMvPolynomialCondition k x ((N + 2) ^ c)
def SubalgebraValuationPrimesCondition : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → D.valuationPrimes U y →
  D.MatrixSubmoduleCondition U B → CoreConditionGeneralPosition D U → x ∈ D.submoduleSubmodule (D.cenImpl U) y → IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x → |t ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).subalgebraInProof k' x ∧ (S.C D).DerivationMvPolynomialCondition k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).SrcTgtCoreConditionToRData σ y y u → (S.C D).SrcTgtCoreConditionToRData σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def PrimeValuationPrimesCondition : Prop := ∀ (D : Dt) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : MatrixMvPolynomialCondition D.n ℚ_[l]), D.valuationPrimes U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : MatrixMvPolynomialCondition D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ subfieldInProof_2 D l M, (∀ a ∈ D.cenImpl U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ subringInProof_13 ε (canonicalHeights_3 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.PtsCondition ∧ Lie.SubringCharZeroCondition ∧ Lie.CharZeroCardCondition ∧ Lie.RangeBoundLieSubalgebraCondition ∧ Lie.IsDomainHenselianLocalRingCondition ∧ SubalgebraEndCondition_2 ∧ IsAlgClosedCondition_2
  selImpl : MatrixSubmoduleCondition_3 ∧ SubalgebraFinrankCondition_2 S ∧ MinimalValuationPrimesCondition S ∧ Top.MatrixLieCondition
  prodEqZero : MulFinTwoEtaFinTwoTheory.TopPrimeCondition ∧ ToMonoidHomUnderTheory.PrimeTopCondition S ∧ PadicFrobenius.BoxSubmoduleCondition S ∧ MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S ∧ MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S ∧ NumberFieldPrimeCondition S
  w : InvariantKernel.EtaleCoordinatesCondition S ∧ InvariantKernel.IsAlgClosedAlgCondition ∧ InvariantKernel.submoduleInProof_11 ∧ InvariantKernel.SpanCondition
  ar : NumberFieldDifferentiableOnCondition ∧ EqvSymCondition ∧ SubalgebraNumberFieldCondition S ∧ SubMembershipValuationCondition S ∧ StdSingleCondition ∧ ContinuousUncurryCondition ∧ DerivationCondition ∧ PrimeValuationPrimesCondition

section
variable {l : ℕ} [Fact l.Prime] {D : Dt}
def subfieldInProof_3 {n : ℕ} (u : ℕ → FlipCondition n ℤ) (g : FlipCondition n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def submoduleInProof_23 {n : ℕ} (L : LieLattice n) (g : FlipCondition n ℚ_[l]) (a : MatrixMvPolynomialCondition n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def lieSub (C : D.BaseBaseIsAlgebraicYData) (k : snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) : Submodule ℚ_[l] (MatrixMvPolynomialCondition D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.TrdegOverCondition_2 D, ∃ u g a, DualCondition C k y u ∧ subfieldInProof_3 u g ∧ submoduleInProof_23 D.L g a ∧ b = canonicalHeights_3 ω *ᵥ a}
end
def SubalgebraPrimeCondition_2 : Prop := ∀ (D : Dt) y k U, (S.C D).subalgebraInProof k y → PushLamCondition D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ lieSub l (S.C D) k y

section
variable (D : Dt) (Γ : Subgroup (memPts D.n))
def ArithmeticActionCastGtCondition (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := f ∈ D.castGtDet ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def MatrixZModCondition (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.subMembership M ≤ Γ ∧ Γ ≤ D.subMembership 3
def AtTopHQCondition (Z : ℕ) (Ξ : Finset (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((arithmeticAction γ y' - y) ⬝ᵥ D.summableGtExp y *ᵥ (arithmeticAction γ y' - y)) < 1 → γ = 1 ∧ y' = y
def IntermediateFieldSubmoduleMatrixData (U : CoeffConstantZeroCondition D.n) (x : MatrixMvPolynomialCondition D.n ℝ) (δ : ℕ) : Prop := D.SubSubmoduleCondition U x ∧ D.minpolyIdentity U x < complexDimension D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.minpolyIdentity U x + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, ArithmeticActionCastGtCondition D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.submoduleSubmodule U x, ∑ i, a i * f i y = 0
def SubmoduleSubmoduleCondition (Ξ : Set (MatrixMvPolynomialCondition D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → CoeffConstantZeroCondition D.n) (x : Fin m → MatrixMvPolynomialCondition D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, IntermediateFieldSubmoduleMatrixData D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ fixedFieldMemIcc Γ (D.submoduleSubmodule (U i) (x i))
end

abbrev submoduleInProof_31 (D₀ D : Dt) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : Dt} (Γ : Subgroup (memPts D.n)) (M : ℕ) (A : Finset (submoduleInProof_31 D₀ D))
abbrev subalgebraInProof_8 (D₀ : Dt) (M : ℕ) := Submonoid (FlipCondition D₀.n (ZMod (M ^ 3)))
def SubalgebraInsertCondition (𝒢 : subalgebraInProof_8 D₀ M) : Prop := ∀ γ₀ ∈ D₀.subMembership 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * isAlgebraicIff γ₀.1 = isAlgebraicIff γ.1 * β
def LogCardCondition_3 (n : ℕ) (X : ℝ) : Prop := IsStarProjectionCondition D ∧ D.n ≤ n ∧ MatrixZModCondition D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : submoduleInProof_31 D₀ D) (Y : ℕ), PrimeMatrixCondition D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, PrimeMatrixCondition D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.TrdegOverCondition_2 D₀, ∃ ω' ∈ W.TrdegOverCondition_2 D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ z x, TrdegOverCondition_2 D ⊤ z ∧ v = isAlgebraicIff z *ᵥ α *ᵥ zeroLocusGt x}
def SubfieldIntermediateFieldCondition (𝒢 : subalgebraInProof_8 D₀ M) (k : snocLast) (X : ℝ) (y : MatrixMvPolynomialCondition D₀.n ℝ) : Prop := (S.C D₀).subalgebraInProof k y ∧ (S.C D₀).DerivationMvPolynomialCondition k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, DualCondition (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def SubmoduleEqvCondition (p p' E Z R : ℕ) (x : MatrixMvPolynomialCondition D₀.n ℝ) : Prop := ∀ g : submoduleInProof_31 D₀ D → FlipCondition D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ MvPolynomialIsHomogeneousCondition_2 (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ AtTopHQCondition D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = aevalIff_2 (α * g α) x
end
def SubmoduleCoprimeCondition : Prop := ∀ D₀, PlaceValuationIdentityCondition D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (submoduleInProof_31 D₀ D)) 𝒢 k x y x' p p' (v : MatrixSubmoduleArithmeticAction p) (v' : MatrixSubmoduleArithmeticAction p')
  (E Z δ R : ℕ), LogCardCondition_3 Γ M A n X → SubalgebraInsertCondition Γ M A 𝒢 → SubfieldIntermediateFieldCondition S M 𝒢 k X x → SubfieldIntermediateFieldCondition S M 𝒢 k X y → SubfieldIntermediateFieldCondition S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → MatrixTranslateIsSymmPhaseCases (S.C D₀) v E (M ^ 3) x y → MatrixTranslateIsSymmPhaseCases (S.C D₀) v' E (M ^ 3) y x' →
  SubmoduleSubmoduleCondition D Γ {b | ∃ α ∈ A, b = aevalIff_2 α x} δ → SubmoduleEqvCondition Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def EvalElimCondition {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : Dt)
def aevalIdentity_2 (U : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n := Submodule.span ℚ {b | ∃ ω ∈ W.TrdegOverCondition_2 D, ∃ a ∈ U, b = ω *ᵥ a}
def algebraMapIdentity_3 (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) : CoeffConstantZeroCondition D.n := D.cenImpl U ⊓ LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin
structure subgroupInProof_4 (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (B : ℕ) : Prop where
  evalInProof_2 : PushLamCondition D U y ∧ ∃ N ≤ B, D.MatrixSubmoduleCondition (aevalIdentity_2 D U) N
  fullEqSingle : IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ algebraMapIdentity_3 D U t, ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def MatrixOverCondition (U : CoeffConstantZeroCondition D.n) (e : FlipCondition D.n ℂ) : Prop := e * e = e ∧ eᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ integralBound (aevalIdentity_2 D U) ∧ ∀ a ∈ aevalIdentity_2 D U, ∀ b ∈ V, matrixInProof_8 (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure DimFinrankCondition (y : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (E : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (δ : FlipCondition D.n ℚ) : Prop where
  tor : D.IntegralIdentityLogCondition 𝔱 x ∧ D.cenImpl 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, MvPolynomialIsHomogeneousCondition_2 N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.submoduleSubmodule (aevalIdentity_2 D U) y ∧ 𝔱 ≤ aevalIdentity_2 D U ⊔ algebraMapIdentity_3 D U t
def MvPolynomialEvalCondition_6 (K : snocLast) (e : FlipCondition D.n ℂ) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := ∀ ν ∈ integralBound 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ integralBound 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def InlCondition {G : Type} [Group G] (ρ : G → ℕ → FlipCondition D.n ℤ) : Prop := ∀ g, expSym 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → expSym N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → expSym N' (ρ g N') (ρ g N)) ∧ (∀ h, expSym N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, expSym N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, TrdegOverCondition_2 D ⊤ z → expSym N (ρ g N * z) (z * ρ g N)
end
def MatrixSubmoduleCondition_5 {n : ℕ} (V : CoeffConstantZeroCondition n) (u : ℕ → FlipCondition n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : Dt} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure KeepKeepData (U : CoeffConstantZeroCondition D.n) (U' : CoeffConstantZeroCondition D'.n) (β : submoduleInProof_31 D D') (e : FlipCondition D.n ℂ) (e' : FlipCondition D'.n ℂ) : Prop where
  fac : MatrixOverCondition D U e ∧ MatrixOverCondition D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ integralBound U, ψ *ᵥ a = e' *ᵥ matrixInProof_8 β *ᵥ a
def SubalgebraEndIdemSupportIdentityData (p E : ℕ) (δ : FlipCondition D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {matrixInProof_8 δ}, π * π = π →
  ∀ a, EvalElimCondition (ψ *ᵥ a) → EvalElimCondition (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def MatrixSubmoduleCondition_6 (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, EvalElimCondition ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def IsAlgClosedCharZeroCondition_5 (Q : ℕ → ∀ {D D' : Dt}, Matrix (Fin D'.n) (Fin D.n) ℂ → FlipCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℝ → CoeffConstantZeroCondition D.n → MatrixMvPolynomialCondition D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' factInProof_3, SubmoduleForAllDataCondition D U₀ → PlaceValuationIdentityCondition D → SubmoduleForAllDataCondition D' factInProof_3 → ∃ c : ℕ, ∀ y ∈ submoduleInProof_2 U₀, ∀ y' ∈ submoduleInProof_2 factInProof_3, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → (S.C D').subalgebraInProof k y' → (S.C D').DerivationMvPolynomialCondition k y' η → subgroupInProof_4 D y U t B → PushLamCondition D' U' y' →
    (∃ N ≤ B, D'.MatrixSubmoduleCondition (aevalIdentity_2 D' U') N) → KeepKeepData ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).SrcTgtCoreConditionToRData σ y y u →
      (S.C D').SrcTgtCoreConditionToRData σ y' y' u' → AdelicGaloisAction.MatrixCastCondition_2 u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def InrGtCondition : Prop := IsAlgClosedCharZeroCondition_5 S fun c _ _ ψ _ _ _ _ X => ∃ N, MatrixSubmoduleCondition_6 ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def MatrixSubmoduleCondition_7 : Prop := ∀ f : ℕ, IsAlgClosedCharZeroCondition_5 S fun c D _ ψ e y U t X => ∀ (K : snocLast) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : MatrixSubmoduleArithmeticAction p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, subringInProof p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ DimFinrankCondition D y U t E x 𝔱 δ ∧ SubalgebraEndIdemSupportIdentityData ψ p E δ ∧ MvPolynomialEvalCondition_6 D K e 𝔱 ∧
      MatrixTranslateIsSymmPhaseCases (S.C D) v E M x y ∧ MatrixTranslateIsSymmPhaseCases (S.C D) v E M y x
def SubringPullCondition : Prop := ∀ D D' : Dt, PlaceValuationIdentityCondition D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  subgroupInProof_4 D y U t B → PushLamCondition D' U' y' → (∃ N ≤ B, D'.MatrixSubmoduleCondition (aevalIdentity_2 D' U') N) → KeepKeepData ψ U U' β e e' → ∃ (K : snocLast) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → DimFinrankCondition D y U t E x 𝔱 δ → SubalgebraEndIdemSupportIdentityData ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' divisorsInProof_3 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → DimFinrankCondition D y U t E x' divisorsInProof_3 δ' →
    SubalgebraEndIdemSupportIdentityData ψ p' E δ' → MvPolynomialEvalCondition_6 D K e divisorsInProof_3 → IsLeast {N | MatrixSubmoduleCondition_6 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : Dt) (Γ : _) (M : ℕ) (A : Finset (submoduleInProof_31 D D₁)) (𝒢 : _) (Y d R : ℕ), LogCardCondition_3 Γ M A n Y ∧ SubalgebraInsertCondition Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ SubmoduleSubmoduleCondition D₁ Γ {b | ∃ α ∈ A, b = aevalIff_2 α x} d ∧ SubmoduleEqvCondition Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', InlCondition D (G := G) ρ → ((∀ g, MatrixSubmoduleCondition_5 𝔱 (ρ g)) ∨ (∀ g, MatrixSubmoduleCondition_5 divisorsInProof_3 (ρ g)) ∨ (InlCondition D' ρ' ∧
          ∀ g, SupportMonomialCondition (ρ g) U U ∧ MatrixSubmoduleCondition_5 (algebraMapIdentity_3 D U t) (ρ g) ∧ AdelicGaloisAction.MatrixCastCondition_2 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def R1Impl : Prop := ∀ D U₀, SubmoduleForAllDataCondition D U₀ → ∃ c : ℕ, ∀ y ∈ submoduleInProof_2 U₀, ∀ k η U, (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → PushLamCondition D U y →
  ∃ N, D.MatrixSubmoduleCondition (aevalIdentity_2 D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def AevalIdentitySubmoduleSubmodule : Prop := ∀ (D : Dt) U y, PushLamCondition D U y → CoreConditionGeneralPosition D (aevalIdentity_2 D U) ∧ ∀ e V x 𝔱, MatrixOverCondition D U e → D.IntegralIdentityLogCondition V y → (∀ a ∈ V, ∀ b ∈ aevalIdentity_2 D U, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D U) →
  x ∈ D.submoduleSubmodule V y → D.IntegralIdentityLogCondition 𝔱 x → D.cenImpl 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ integralBound 𝔱) ∧ ∃ (ε : FlipCondition D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (matrixInProof_8 '' W.TrdegOverCondition_2 D) ∧ (∀ ω ∈ W.TrdegOverCondition_2 D, ∃ z : ℂ, ε * matrixInProof_8 ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • comapIdentity x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ integralBound 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ integralBound 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ integralBound 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ integralBound 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (integralBound 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((integralBound 𝔱).map ε.mulVecLin) ≤ 7))

def ExtCondition : Prop := Ext S → SubmoduleValuationSubringCondition S
def ExtCondition_3 : Prop := Ext S → AevalIdentitySubmoduleSubmodule
def ExtCondition_2 : Prop := InvariantKernel.EtaleCoordinatesCondition S → SubalgebraValuationPrimesCondition S
def DetRankCondition : Prop := SubalgebraValuationPrimesCondition S → ContainsSpecialLinearCardCondition_2 S
def ExtCondition_5 : Prop := Ext S → ContainsSpecialLinearCardCondition_2 S → AevalIdentitySubmoduleSubmodule → SubalgebraPrimeCondition_2 S
def CoefficientNormFamCondition_2 : Prop := Ext S → SubmoduleValuationSubringCondition S → SubalgebraPrimeCondition_2 S → AevalIdentitySubmoduleSubmodule → R1Impl S
def ExtSubalgebraCondition_3 : Prop := Ext S → SubmoduleValuationSubringCondition S → SubalgebraPrimeCondition_2 S → AevalIdentitySubmoduleSubmodule → MatrixSubmoduleCondition_7 S
def SubmoduleSizeNumberFieldCondition : Prop := Ext S → AevalIdentitySubmoduleSubmodule → SubringPullCondition
def ExtSubalgebraCondition_5 : Prop := Ext S → SubmoduleCoprimeCondition S
def ExtSubalgebraCondition_2 : Prop := ContainsSpecialLinearCardCondition_2 S → MatrixSubmoduleCondition_7 S → SubringPullCondition → SubmoduleCoprimeCondition S → InrGtCondition S
def ExtSubalgebraCondition : Prop := Ext S → AevalIdentitySubmoduleSubmodule → SubalgebraValuationPrimesCondition S → R1Impl S → InrGtCondition S → subalgebraInProof_25 S
theorem subalgebraInProof_88 (x : Ext S) (h1 : ExtCondition S) (h2 : ExtCondition_3 S) (h3 : ExtCondition_2 S) (h4 : DetRankCondition S) (h5 : ExtCondition_5 S) (h6Impl : CoefficientNormFamCondition_2 S)
    (h7 : ExtSubalgebraCondition_3 S) (h8Impl : SubmoduleSizeNumberFieldCondition S) (h9Impl : ExtSubalgebraCondition_5 S) (h10Impl : ExtSubalgebraCondition_2 S) (h11Impl : ExtSubalgebraCondition S) : subalgebraInProof_25 S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  h11Impl x (h2 x) (h3 x.w.1) (h6Impl x (h1 x) r (h2 x)) (h10Impl (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (h8Impl x (h2 x)) (h9Impl x))
end PureShimura.SpecialClosureComplexity
