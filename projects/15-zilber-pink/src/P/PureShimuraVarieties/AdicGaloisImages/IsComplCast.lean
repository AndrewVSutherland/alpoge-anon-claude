import P.PureShimuraVarieties.AdicGaloisImages.ArithmeticActionToGrpCondition
import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages
open Matrix

section
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
def valuationSubringArithmeticAction (g : FlipCondition n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def PolynomialIdentityCondition (d : FlipCondition n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure SubalgebraEndIdemSupportIdentityData (T : Finset ℤ) (P : ℤ → FlipCondition n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  killingFormEqZero : ∀ k l, k ≠ l → P k * P l = 0
  colIdentity : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def filterPadicAlgCl (P : ℤ → FlipCondition n K) (g : FlipCondition n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def ElimInrCondition_2 (P : ℤ → FlipCondition n K) (U : CoeffConstantZeroCondition n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def CharZeroModelCondition_2 (g : FlipCondition n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def Dv {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def RankMatrixCondition (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def UniformBoundsCondition (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData) (ℓ : ℕ) [Fact ℓ.Prime], MatrixMvPolynomialCondition D.n ℝ → Prop) (S : EvenAevalIdentityValuationData) : Prop :=
  ∀ (D : Dt) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def IsAlgClosedAlgCondition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, RankMatrixCondition ℓ j
def PrimeAddSubmonoidCondition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : FlipCondition n ℚ_[ℓ]), Dv ℓ 2 (g - 1) → CharZeroModelCondition_2 (g.map j)
def AddSubgroupSubmoduleCondition_2 : Prop := ∀ n (L : LieLattice n) (g : FlipCondition n ℂ), valuationSubringArithmeticAction L g → CharZeroModelCondition_2 g → ∃ 𝔥 : Set (FlipCondition n ℂ),
  (∀ x ∈ 𝔥, PolynomialIdentityCondition L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, DerivationIntermediateFieldCondition 𝔥 W ↔ DerivationIntermediateFieldCondition {g} W
def BasisIntermediateFieldCondition : Prop := ∀ n (L : LieLattice n) (p : FlipCondition n ℂ), PolynomialIdentityCondition L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → FlipCondition n ℂ) (t : ℤ → ℝ), SubalgebraEndIdemSupportIdentityData L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def IntegralBoundCenCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ 𝔥 : Set (FlipCondition D.n ℂ), (∀ x ∈ 𝔥, PolynomialIdentityCondition D.L x ∧ ∀ c ∈ integralBound (D.cenImpl (D.subDep y)), x *ᵥ c = 0) →
  (∀ T P, SubalgebraEndIdemSupportIdentityData D.L T P → (∀ x ∈ 𝔥, filterPadicAlgCl P x) → ElimInrCondition_2 P (D.subDep y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ integralBound (D.cenImpl (D.subDep y))) ∧ ∀ W, DerivationIntermediateFieldCondition 𝔥 W → ∃ W', IsCompl W W' ∧ DerivationIntermediateFieldCondition 𝔥 W'
def PrimeSubmonoidCondition : Prop := BasisIntermediateFieldCondition → IntegralBoundCenCondition
def LamSurjectiveCondition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (FlipCondition n ℚ_[ℓ])), (∀ g ∈ H, Dv ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, DerivationIntermediateFieldCondition ((·.map j) '' {g ∈ H | Dv ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ DerivationIntermediateFieldCondition ((·.map j) '' {g ∈ H | Dv ℓ 2 (g - 1)}) W') →
    ∀ W, DerivationIntermediateFieldCondition (H : Set (FlipCondition n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ DerivationIntermediateFieldCondition (H : Set (FlipCondition n ℚ_[ℓ])) W'
def PolynomialIsIntegralCondition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, RankMatrixCondition ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure Bc (D D₁ : Dt) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : FlipCondition D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  cenImpl : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → MatrixMvPolynomialCondition D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def IsAlgClosedCondition_2 : Prop := ∀ (D : Dt) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, Bc D D₁ f ι Ω
def MvPolynomialExpCondition : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : Dt) f ι Ω (θ : ℂ) T P, Bc D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → SubalgebraEndIdemSupportIdentityData D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → FlipCondition D₁.n ℚ_[ℓ], SubalgebraEndIdemSupportIdentityData D₁.L T P₁ ∧
    (∀ U, ElimInrCondition_2 P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → ElimInrCondition_2 P U) ∧ ∀ (g : FlipCondition D.n ℚ_[ℓ]) (g₁ : FlipCondition D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → filterPadicAlgCl P (g.map j) → filterPadicAlgCl P₁ g₁
def SubmoduleCardCondition_2 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : Dt) (g : FlipCondition D.n ℚ_[ℓ]), valuationSubringArithmeticAction D.L g → ∃ (L' : LieLattice D.n) (J : MatrixMvPolynomialCondition D.n ℝ) (h : J ∈ pts L')
  (e : ℕ) (A A' : FlipCondition D.n ℤ) (α : FlipCondition D.n ℚ), D.subsemiringDep ⟨_, L', J, h⟩ α ∧ (isKillingDistinct L' ℤ).det = (isKillingDistinct D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    Dv ℓ 0 (α.map Rat.cast * g⁻¹) ∧ Dv ℓ 0 (g * α⁻¹.map Rat.cast)
def SubringNumberFieldCondition : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (LieLattice n × MatrixMvPolynomialCondition n ℝ), 𝒟.Finite ∧ ∀ (L : LieLattice n) J (h : J ∈ pts L), (isKillingDistinct L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ pts p.1) (κ : memPts n), Dt.subsemiringDep ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (algebraMapIffMul κ)

def CastMatrixCondition_2 : Prop := ∀ D : Dt, (∀ g : FlipCondition D.n ℤ, valuationSubringArithmeticAction D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, matrixInProof_4 (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.subMembership 1, γ.1 = g) ∧ ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
def AddSubgroupMatrixCondition (S : EvenAevalIdentityValuationData) : Prop := UniformBoundsCondition (S := S) fun D C ℓ _ y => (∀ σ u, C.SrcTgtCoreConditionToRData σ y y u → (∃! g, subfieldInProof_3 ℓ u g) ∧
    ∀ u', C.SrcTgtCoreConditionToRData σ y y u' → ∀ N, 0 < N → expSym N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (FlipCondition D.n ℚ_[ℓ]), C.matrixZMod ℓ s y = H ∧ ∀ g ∈ H, valuationSubringArithmeticAction D.L g ∧ Dv ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, AdelicGaloisAction.HdImpl D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def MatrixCastCondition_6 : Prop := ∀ (D D₁ : Dt) (C : D.BaseBaseIsAlgebraicYData) (C₁ : D₁.BaseBaseIsAlgebraicYData) f ι Ω σ y u v, Bc D D₁ f ι Ω → C.SrcTgtCoreConditionToRData σ y y u →
  C₁.SrcTgtCoreConditionToRData σ (matrixInProof_4 (ι.map Int.cast) *ᵥ y) (matrixInProof_4 (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → expSym N (v N * ι) (ι * u N) ∧ expSym N (v N * Ω) (Ω * v N)
def SubmoduleCondition_11 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : LieLattice D.n) J (h : J ∈ pts L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : FlipCondition D.n ℤ) (α : FlipCondition D.n ℚ), 0 < d → D.subsemiringDep ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).SrcTgtCoreConditionToRData σ y y u ∧ expSym (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, zeroLocusGt a ∈ D.subDep y → ∃ b, (N : ℚ) • α *ᵥ zeroLocusGt a = zeroLocusGt b
def IsAlgClosedMvPolynomialCondition (S : EvenAevalIdentityValuationData) : Prop := UniformBoundsCondition (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, valuationSubringArithmeticAction D.L g →
  (∀ h ∈ C.matrixZMod ℓ s y, Dv ℓ c (h - 1) → Dv ℓ 0 (g * h * g⁻¹)) → ∀ a, zeroLocusGt a ∈ D.subDep y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def GeneralPositionBoundedDegree : Prop := SubmoduleCardCondition_2 → SubringNumberFieldCondition → ∀ S, AddSubgroupMatrixCondition S → SubmoduleCondition_11 S → IsAlgClosedMvPolynomialCondition S
def MatrixZModSubDepCondition (S : EvenAevalIdentityValuationData) : Prop := UniformBoundsCondition (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → FlipCondition D.n ℚ_[ℓ]), SubalgebraEndIdemSupportIdentityData D.L T P →
  (∀ g ∈ C.matrixZMod ℓ s y, filterPadicAlgCl P g) → ElimInrCondition_2 P (D.subDep y)
def MatrixZModSubDepCondition_2 : Prop := ∀ S, IsAlgClosedMvPolynomialCondition S → MatrixZModSubDepCondition S
def InrGtCondition (S : EvenAevalIdentityValuationData) : Prop := UniformBoundsCondition (S := S) fun D C ℓ _ y => ∀ j, RankMatrixCondition ℓ j → ∀ s T (P : ℤ → FlipCondition D.n ℂ), SubalgebraEndIdemSupportIdentityData D.L T P →
  (∀ g ∈ C.matrixZMod ℓ s y, Dv ℓ 2 (g - 1) → filterPadicAlgCl P (g.map j)) → ElimInrCondition_2 P (D.subDep y)
def ExtSubalgebraCondition_2 : Prop := PolynomialIsIntegralCondition → IsAlgClosedCondition_2 → MvPolynomialExpCondition → MatrixCastCondition_6 → ∀ S, AddSubgroupMatrixCondition S → MatrixZModSubDepCondition S → InrGtCondition S
def HImageDisjointAckConditionCondition : Prop := IsAlgClosedAlgCondition → PrimeAddSubmonoidCondition → AddSubgroupSubmoduleCondition_2 → IntegralBoundCenCondition → LamSurjectiveCondition → Nonempty EvenAevalIdentityValuationData → (∀ S, AddSubgroupMatrixCondition S ∧ InrGtCondition S) → ArithmeticActionToGrpCondition_2

end PureShimura.AdicGaloisImages
